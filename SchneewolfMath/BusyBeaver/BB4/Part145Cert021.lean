import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c1899M : Machine 4 := unpackMachine4 25387044477
noncomputable def c1899tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000b18ad03000000cb614000118ad850002800040c000000006000003a2b180000118ac600002ba2b40c
noncomputable def c1899tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113a800073a0018e8c66b805446319ae001918c66b805401d19ae01500000c080c9800071a0018001a6b80543a319ae
noncomputable def c1899tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c1899tlll c1899tllr
noncomputable def c1899tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113a81d1ac6ad6a003ab18a8981d1ac603260746b1993a800eac6ad6a0001ce8a89800eac644ea003ab1a75a800eac6
noncomputable def c1899tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa89c631ac664eae8c6b1a75aba31ac6ad6ae8c6b180c9ba31ac69d6a0746b1ab5a81d1ac62a26e8c6b1913aba31ac6
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733692299974) c1899tlrl c1899tlrr
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704353003322) c1899tll c1899tlr
noncomputable def c1899trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46315b3000ae8c568c002c6315a3000007456ceb5ac631ac644eb18c6b1993ac631ac69d6b18c6b1800280065a3
noncomputable def c1899trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275a800e8d72a26003a35d13a800e8d764ea003a35c05446318cf0150074633c0543a318cf0018e8c633c00646318cf
noncomputable def c1899trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610672335) c1899trll c1899trlr
noncomputable def c1899trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113aba318d7ad6a074635ca89ba318d70326e8c635d93a81d18d72a26074635c0c981d18d744ea074635e75a81d18d7
noncomputable def c1899trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6b18c635d93ac6318d79d6b18c635c0c9c6318d79d6ae8c635eb5aba318d72a2718c635d13ac6318d7
noncomputable def c1899trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733751412951) c1899trrl c1899trrr
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230968023) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54163348166) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62e8c40e8800e8c56e8ac0030000), (unpackWindows 10 3 5 0x2b5aceb564ea89d40c99513001802a00028000), c1899t⟩
theorem c1899tlll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlll.values = true := by
  decide +kernel
theorem c1899tllr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tllr.values = true := by
  decide +kernel
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c1899tlll c1899tllr (by decide +kernel) c1899tlll_closed c1899tllr_closed
theorem c1899tlrl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlrl.values = true := by
  decide +kernel
theorem c1899tlrr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlrr.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733692299974) c1899tlrl c1899tlrr (by decide +kernel) c1899tlrl_closed c1899tlrr_closed
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704353003322) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trll_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trll.values = true := by
  decide +kernel
theorem c1899trlr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trlr.values = true := by
  decide +kernel
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610672335) c1899trll c1899trlr (by decide +kernel) c1899trll_closed c1899trlr_closed
theorem c1899trrl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trrl.values = true := by
  decide +kernel
theorem c1899trrr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trrr.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733751412951) c1899trrl c1899trrr (by decide +kernel) c1899trrl_closed c1899trrr_closed
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230968023) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54163348166) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 1070244477
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00803e033003030300f1
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 1076708477
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdc0080f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33c3fb3fe00cf03e0cfb3c2cc0b0c200fb33e
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1076716477
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43cd3330fcc03c4c0c3c30cf000c00f03fc00cc
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c3fb3fe30cf03e0cfb3c2cc0b0c200fb33e
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1076788477
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdc0080f13330fcc0fc4c0c3c30cf000c00f03fc00cc
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c3fb3fe30cf03e0cfb3c2c3083c200fb33e
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1076796477
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc30300cc33303f000c00f033c0ff0
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3fb3fe30cc03e0fc43fdc00b03e
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 1079844477
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00803e033003030300f1
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 2363044477
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc330cccf33c0f833ec308cc200fb33e
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 3643044477
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc330cccf33c0f833ec308cc200fb33e
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 4923044477
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc330cccf33c0f833ec308cc200fb33e
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 6203044477
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c0080f10fc73023330f0c03303f000c00f03030fcc
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc30f3cccc330ccc0f3c3f833eccf803ecf08fc2c0fb3fe
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 8763044477
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc330cccf33c0f833ec308cc200fb33e
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 11323044477
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002cc080f10fc40023c300cc00c00f03030ccc
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330c3c03330cc333c0f833ec308cc200fb33e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 12603044477
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330203080f10fc70023c300cc00c00f03030ccc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc330cccf330cfb33e330803ec0f8033
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 16443044477
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33020fc700233c7ccc03c7cf10330f0cfc30c0c00c00f0f030ccc
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ccfc330ccff33ccfb03e0cfbcc2c308cc200f8c33
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 17723044477
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc330cccf33c0f833ec308cc200fb33e
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 19003044477
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0b0c2330b3020fc70020308fcc33303cc3c3003003c0c0c03300f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccff30ccf3fe30ccf33c3fb33e03fb03e3f0803e0cf83fe
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 21563044477
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc330cccf33c0f833ec308cc200fb33e
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 22843044477
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc330cccf33c0f833ec308cc200fb33e
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 24123044477
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f10fc70023c300cc00c00f03030ccc
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc330cccf33c0f833ec308cc200fb33e
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 25403044477
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c0080f10fc73023330f0c03303f000c00f03030fcc
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfc333cff8c333ccc33eccf803ecf08fc2c0fb0fe
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 1086244477
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008fcc03c43f10330ccc00c03f030303cc
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f30ffb3fec0f80fec3f8c33
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 1115068477
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00800e00cc0cd00c0c0c03c4002
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 1147068477
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf330cfb0c200f8c33cc080cdc008f0c00c0c0c03c40c2
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 11329476477
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc00803330cc0cd00c0c0c03c4002
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 24129476477
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0ccf0c230ccf33cc080cdc008f0c00c0c0c03c40c2
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 1089492477
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf002cc0b0c23c300f100c033030300cd
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 1089508477
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf33cc0b0c200cc0cdc008f0c00c0c0c03c4302
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 1089516477
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf302c308c3303c40cd00c0c0c3c33002
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 1115148477
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e303803303f400200c0c0c03c7002
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 1147148477
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330cccf3ecf08c3e03fb0c2c00b30203c40303030f0c03f43c2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 1102380477
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc400f1303c7c0f10c330f0cc000c0300ccc033f0cc
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0ccc00ef003b0033303f7c0fd3cfc7f3f1003f4c002
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1134380477
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1003c403f10cfc4f0cc000c0300c0c333f0cc
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc03e0c0ccc002003f4c0fdf03f4c03e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 1089588477
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccf3c2c3083c230cc0fdc008f0c00c0c0c03c7302
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 1092796477
noncomputable def c1933tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85a066becd21680006b34ada0001acd0b6819afb34000af6bec90002c9afb2400000000600002800050c000a66bec90b680006b34
noncomputable def c1933tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2da126becd0b6abdafb3485aaf6becd2b6abdafb342da0f6becd21683dafb342daa66becd216a99afb34adaa66becd2b683dafb34
noncomputable def c1933tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2982881721140) c1933tlll c1933tllr
noncomputable def c1933tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadaa004acd2b680012b342daa004acd216a8012b34adab26becd0b680012b34ada126becd0b6ac9afb3485ab26becd21680012b34
noncomputable def c1933tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5b024dac1b56cd7b6b0405b024dac1b42c0936b0405b35edac10000d7a4a0400000cd7950000d7b5e56d0b35edac1
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1933tlrl c1933tlrr
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295737285428) c1933tll c1933tlr
noncomputable def c1933trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb56c03360fad0b000091a016c03360fad0b00cd83eb42c0935f56d5b024d7d5b42cd7b5f56d5b35ed7d5016c0935f540550000302
noncomputable def c1933trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3daf483b42c000252ad5b000094a000066bd20ed0b024d83eb42cd7b60fad5b35ed83e016c09360fad5b024d83e
noncomputable def c1933trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24484173886) c1933trll c1933trlr
noncomputable def c1933trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85a126bdb6eb6abdaf6db000b26bdb6cb6849af6dbada0f6bdb6cb6abdaf6db000af6bdb6cb683daf6db85a0f6bdb6e16abdaf6db
noncomputable def c1933trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b6a80126dbada00049b6cb6a80126db85aa0049b6cb6800126db2dab26bdb6e16ac9af6dbadab26bdb6e16800126db
noncomputable def c1933trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2982932051675) c1933trrl c1933trrr
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671114923) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24484173781) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12935ef6bccd7824d6bda03340030000), (unpackWindows 11 3 5 0x16adad0b00b6adab0b54b6ad6d085a05b400028000), c1933t⟩
theorem c1933tlll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlll.values = true := by
  decide +kernel
theorem c1933tllr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tllr.values = true := by
  decide +kernel
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2982881721140) c1933tlll c1933tllr (by decide +kernel) c1933tlll_closed c1933tllr_closed
theorem c1933tlrl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlrl.values = true := by
  decide +kernel
theorem c1933tlrr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlrr.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1933tlrl c1933tlrr (by decide +kernel) c1933tlrl_closed c1933tlrr_closed
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295737285428) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trll.values = true := by
  decide +kernel
theorem c1933trlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trlr.values = true := by
  decide +kernel
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24484173886) c1933trll c1933trlr (by decide +kernel) c1933trll_closed c1933trlr_closed
theorem c1933trrl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trrl.values = true := by
  decide +kernel
theorem c1933trrr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trrr.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2982932051675) c1933trrl c1933trrr (by decide +kernel) c1933trrl_closed c1933trrr_closed
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671114923) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24484173781) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 1095996477
noncomputable def c1934tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef78073d642bde0037591ef7800dd642bde01cf590002800050c000000006035428000180d52e00006000029a33d24
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1faa00039dd00000346655faa0000b992ea8001bb15faa000068d7ea80000a040000003281000119a4a05faa0003995
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489011044) c1934tll c1934tlr
noncomputable def c1934trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1efd0003a4e000a6ee5fa405500003027bf400028d8af78e797e92bde06e5fa5ef781b97e9015e39e5fa5ef78e797e9
noncomputable def c1934trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x174037734cafd0073cd37bf401cf34cafd000dcd32bf4001a9d80001a33483000a001a2adefd000dcd3
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24965356110) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489910761) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ba68cc03980d1001a00180018000), (unpackWindows 9 3 5 0x3dfa2bf402e9faa3def2bde02bc0028000), c1934t⟩
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tll.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tlr.values = true := by
  decide +kernel
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489011044) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trl.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934trr.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24965356110) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489910761) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 1099196477
noncomputable def c1935tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x86aaf6bf170b8ac9afc5c86aa66bf170b8abdafc5cae2af6bf170002c9afc242e2a66bf17000299afc2400000000600002800050c000af6bf092b8a99afc5c
noncomputable def c1935tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd570d7deb0710d35f7ac10000d7b5e5405c35f7ac1c570d7deb0400000032810000d7a4a06b8a8012c5c86ab26bf170b8a8012c5c86aa004b17000000cd795
noncomputable def c1935tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2992193076316) c1935tlll c1935tllr
noncomputable def c1935tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1700935f5715c024d7d5d570d7b5f5710d35ed7d5d434d7b5f5750d0257ac10170d7b5f5755c0257ac10170095eb0715c0257ac1c434095eb0715c35ed7d5
noncomputable def c1935tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b8819afd3686a066bf4dab880006d3686a0001b4d8b8819afd36c434000246b50d000091ac4340935f5750d024d7d501540000c08b880006d36
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3666830743509) c1935tlrl c1935tlrr
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3645678516929) c1935tll c1935tlr
noncomputable def c1935trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd57003360fb10d00cd83e86a0004b4d805c00cd83ec57003360fa1a849afd362e20004b4d8b8849afd36ae20f6bf4da1a83dafd36ae2126bf4dab880012d36
noncomputable def c1935trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc570000252b55c000094ad57009360fb10d024d83ed43409360fb50d35ed83e017009360fb55c35ed83e0170d7b60fb15c35ed83ec434d7b60fb15c024d83e
noncomputable def c1935trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3645622769726) c1935trll c1935trlr
noncomputable def c1935trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae2b26bdb8e1aac9af6e386aaf6bdb8c002c9af6e32e2b26bdb8c002bdaf6e32e2af6bdb8c0003daf483d434000252800019af483000a0019aaeb8abdaf6e3
noncomputable def c1935trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b880012beb86a0004afaeb8849afbeb86a126befacb880012bebae20f6befae1a83dafbebae2a0049b8e1aa80126e32e20f6befacb8849afbeb
noncomputable def c1935trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793092630243) c1935trrl c1935trrr
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370744023370) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 792486149430) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12935ef6bccd7824d6bda03340030000), (unpackWindows 13 3 5 0x6a1ac435aae315c00b886ab5c54b8ac350ae205c400028000), c1935t⟩
theorem c1935tlll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlll.values = true := by
  decide +kernel
theorem c1935tllr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tllr.values = true := by
  decide +kernel
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2992193076316) c1935tlll c1935tllr (by decide +kernel) c1935tlll_closed c1935tllr_closed
theorem c1935tlrl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlrl.values = true := by
  decide +kernel
theorem c1935tlrr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlrr.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3666830743509) c1935tlrl c1935tlrr (by decide +kernel) c1935tlrl_closed c1935tlrr_closed
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3645678516929) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trll.values = true := by
  decide +kernel
theorem c1935trlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trlr.values = true := by
  decide +kernel
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3645622769726) c1935trll c1935trlr (by decide +kernel) c1935trll_closed c1935trlr_closed
theorem c1935trrl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trrl.values = true := by
  decide +kernel
theorem c1935trrr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trrr.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793092630243) c1935trrl c1935trrr (by decide +kernel) c1935trrl_closed c1935trrr_closed
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370744023370) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 792486149430) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 1108796477
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fcc03c43f13030f0c00c0c303cc0ccc
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3ce30ccf33c03b30ecc0b0c2cf0b0ce
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 1118396477
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c43f103f4ccc00c0c0c3c30fcc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf38c333ccf30ec30b3c2c03b0ce
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 1124796477
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f40ffd03fc73fcc003c400fdccf3330cc0cf30300c000c33030cc0303fcc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f300fcc33f303fcccffe0c0ccc0fe30008c03e30ffb3033
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 1140796477
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3fe30cf03e0ff7002c3f83f13f300f1303003033c0ff033300fd
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 1150396477
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec0fb0fe30cc3fd0fc40fd3f300303030ccc03c7002
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 1156644477
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1000830c00c000c3030f0c
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cecc080c2c308033
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 1159852477
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c4030303000d
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 1159860477
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0cdc0080ce00c40f100c0c30303000d
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 1159868477
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00830d00080f100c0c0c3c3000d
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cecc080c2c308033
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 1159876477
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c37002cc080f100c0c0c3c3000d
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cccf3303cc0330f0b3c20338c33
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 1159892477
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c4030303000d
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 1159900477
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c330f3400d03370020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 1159908477
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccc330ccc0ce030b0c200cf0020c3400203c40303030f0c0037302
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 1159916477
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc33303380c2c308033c00800d0c34f0c00c0c0c03c7302
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 1159932477
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f700203380f100c0c30303003d
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 1159940477
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c3c303033c31
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33333bcce30cc0ce33f7cfdc00b0ce
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 1159956477
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c4030303003d
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 1159972477
noncomputable def c1953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403103c70f1cf30fcc3333ccc0f33fcc
noncomputable def c1953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1953tll c1953tlr
noncomputable def c1953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc0f40fd3fc7ff100f70fd
noncomputable def c1953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f3b3ce30ccccec0380cec33bcce
noncomputable def c1953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1953trl c1953trr
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953tll_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tll.values = true := by
  decide +kernel
theorem c1953tlr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tlr.values = true := by
  decide +kernel
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1953tll c1953tlr (by decide +kernel) c1953tll_closed c1953tlr_closed
theorem c1953trl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trl.values = true := by
  decide +kernel
theorem c1953trr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953trr.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1953trl c1953trr (by decide +kernel) c1953trl_closed c1953trr_closed
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 1159980477
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080ce03c4030303003d
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 1159988477
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3303380c2c308c33c00803d0cf4f0c00c0c0c03c7302
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 1159996477
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0833dc0080f100c0c0c3c3003d
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3333ccc0cec3083c2cf08c33
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 1163044477
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c080f100c0c0c3c30002
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0cec30800e0c38033
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 8846244477
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0338c3303c40303033002
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 21646244477
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30038c30e30f08c00230308cfc2003c430cc0f3300cf0000c000f00c03003f1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cff0ff3c33cf03f3000fc33330fccf0033003380cce0c0cf00f3
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 22926244477
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0338c3303c40303033002
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 1172644477
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf302c3080ce3c300f100c03303033002
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 1175852477
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf103340313c300cc0cc400c3030f3000c0c3033c030c
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccc0330c380ce30cc0c2c308302000b002cc0800e
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 1175860477
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc3cd00340cdc0080310cc4cf000c0c3030300f1
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1175868477
noncomputable def c1964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330f37002033833100c0cf030300f1
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1964t⟩
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  decide +kernel
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1175892477
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0ce30cf0c2c00b302cf080f13c303313fc00300cc0cf030303cd
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 1175900477
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3cdc0080ce303033100c0cf03fc00f1
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 1175908477
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccf3c2cc080c2c3080ce
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 1175916477
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4c0c00c0cf03fc0f0c
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccf3c2cc080c2c3080ce
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 1175932477
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10cf7c31f330c310cc4c0cf030cf000c3c30f3c0ccc
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccccec0380cef338ffdfff7cfdfcf4cfd0ff7002
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 1175940477
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f433103c4cf13033c0c00c3c3033c3c31
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0ce333bccef3f43fd3cf7f3d33f7002
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 1175972477
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc43cc3030ccc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38c33033b0ce0f38ffdc008cfd03c43f10ff700e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 1175980477
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4c0c3330fccf3c0ff000c3c3033c3ff0
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce30cf00e033b0ce0ff4ffd03c43f133f7002
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 1175988477
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccf3c2030b0c20f080ce
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1175996477
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330cc3333ccf3c2030b0c20f080ce
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 1179044477
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cf0c20338c33cc0b0020c08f0c00c0c0c03c40c2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 1182244477
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c3080ce30cf002cc08f0c00c0c0c03c40c2
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1188644477
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3303c40303033002
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1191852477
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303fbc0dc008cfef3c40f133c4c0c00c3030f030c0d
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1191860477
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0fec334c0d0337002c3c703103c4c0c00c0c3000c400d
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1191868477
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080fe03c40303030c0d
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1191892477
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023034f0d0008f0c00c000c30300f1
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc0fecc080c2c308033
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1191900477
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0080fe033400d30343cd0cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 1191908477
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd33c7cf13034c31f0c4c0c00c3c30f0300f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303f8cfef3f833e3cf8c3ec00803ef0fbf3e
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 1191932477
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303fbcfdc008cfef0f40f130f4c0c00c3c30f030cfd
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1191940477
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303fbcfdc008cfef0f40f130f4c0c00c3c30f0c4cfd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1191956477
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfe30f7c3d00c0c0c03c7002
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 1191972477
noncomputable def c1987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe30cf00230f4cfd00f83cc30c4c0c00c3c3003300f1
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  decide +kernel
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1191980477
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f73f1c3c43f13fc4c313f33fcc3330030f0c0c0cf3300f1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf3fe30cccfe03fb0fef3fb0023ff7ffd0ff70fd33f7cfdcff703e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 1191988477
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c0080fe03c40303030c3d
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 8875044477
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302fc0b002f0083023c300f100c000c3030002
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cc330cccf333cf80fec30bcc230f8033
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 8878244477
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c08f0c00c000c30300f1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303cc33c3080fe00cc333
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 21678244477
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0f100c0c0c0333002
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1204652477
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc33303cc0fc0ff000c00f033c0c0c
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0fe0ffb3fe00fb03e0fc43cdc0080fe
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1204660477
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc3f300310fc0ff000c0c3033c0c0c
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303fb0fecffb00200340cd0f3703e
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 1204668477
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30ff000c0cf00fc0c0c
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3fecff80fe0f37002c0fb0fe
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 1204692477
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4f0c3330fcc0fc0ff000c033033c0c0c
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccc0fec3fb3fecf0b03ec00b302c30b33e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 1204700477
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ccc3f30ff000c0cf00fc0c0c
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0fecffb03e0fc43cdc0080fe
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 1204708477
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c083f13f300f10f34c0c3c303f000c0cf03fc0ccc
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33cff803330cf33e03fb3c2030b0c2c0fb0fe
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 1204716477
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf370023f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccf0fecff8c33c0fb33e030b0c2cf080fe
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 1204732477
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03e0ff700203f80f13330fcc3fc003033c03f030303f1
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 1204740477
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1f0c40f13f30ccc0f33fccffc03f03fc0cf000c3c30f3c0c0c
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cff8c33f3fb0fe33f83fec0fbffdc0083fd33f7cfd3ff40fe
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 1204748477
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43cc3f300f13fc0c0c00c0cf00fc0ccc
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330ffb3fe3ffb0fec00b03e03f8cfe
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 1204772477
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03e0ff700203f80f13330fcc3fc003033c03f030303f1
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 1204780477
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0fecffb03e0ff700203f80f13330fcc3fc003033c03f030303f1
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 1204788477
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff70023f300f10fc4c0c3c303f000c0cf03fc0ccc
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33c3fb3fe30cf03eccf83c2030b0c2cf080fe
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 1204796477
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3002cc083f13f300f10ff4c0c3c303f000c0cf03fc0ccc
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3cff8c330ccf33e03fb3c2c3083c2c0fb0fe
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 1207852477
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1f3330cc3333c0c00c0c0c03300f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe03fb0fef3fb00200f8fcd0f373cdff3703e
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 1207860477
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f100c4cccf330c0c00c0c30f0300f1
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333f80fec3fbcfec008fcdff343cd03370cdcf3703e
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 1207868477
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13333ccc00c0c0cf0300f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3f8c33c0f80fe3f37fcdc00b0fe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 1207892477
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c00c0330303030c
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc7ff10f37cf1ff300f133c43f1
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfecf0b03eccfb0c2c00b30203083c2
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc3333fbcfecffbc33
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 1207900477
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd30343f13fc7ff103c4cf1ff300310cc7cf1
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2011tll c2011tlr
noncomputable def c2011trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2cf0bfcdc00b30203343cd0c34f0dfc34fcd
noncomputable def c2011trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf3333fbcfeccf80fec3fb3fe
noncomputable def c2011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2011trl c2011trr
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011trl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trl.values = true := by
  decide +kernel
theorem c2011trr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trr.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2011trl c2011trr (by decide +kernel) c2011trl_closed c2011trr_closed
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 1207908477
noncomputable def c2012tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fcc3c33f0c00c0c0cf030ccc
noncomputable def c2012tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdffc40cdf3c43f13fc4ccd
noncomputable def c2012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2012tll c2012tlr
noncomputable def c2012trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3ec30b3c20c0b302030b03e
noncomputable def c2012trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfc330cccf33cff8033c3f8cfef3f8c33
noncomputable def c2012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2012trl c2012trr
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tll_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tll.values = true := by
  decide +kernel
theorem c2012tlr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tlr.values = true := by
  decide +kernel
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2012tll c2012tlr (by decide +kernel) c2012tll_closed c2012tlr_closed
theorem c2012trl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012trl.values = true := by
  decide +kernel
theorem c2012trr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012trr.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2012trl c2012trr (by decide +kernel) c2012trl_closed c2012trr_closed
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 1207916477
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c23000bc00200fc430f10f3c403cd0f330ff0c0c330f00c000c0300c3cc3000f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccff3300ccc30333c0ccf3330c3f8cf3e003f8c03ef330bc3c230cf83cfe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 2) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 1207932477
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4ccc00c0c0cf033ccc
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe30cf03e3ff7ffdc0080fe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 1207940477
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f40f133c7cf1f030ccc00c3c303033c31
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfefff7002f3f43fd3ff703e
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 1207948477
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33c7cf10fc4ccc00c0c0cf0300f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cc0fefff7002c0f8cfe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 1207972477
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7fcc03c7cf10f30cccf330c0c00c03f0f030fcc
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc3fe33fbcfecffb03e03fbffd0ff4ffdc00b0fe
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 1207980477
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c7ccc3f33c0c00c0c0c3333fcc
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3333fbcfecffb03e03fbffd0ff4ffdc00b0fe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 1207988477
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c00c0c0cf033f0c
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020ff4ffdfff4ff133c7cf10fc7ff1
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeccf80fec3fb3c2030b0c20f0b03e
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccfffe0ffb3fe3ff8c33
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 1207996477
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330bc002f030803fd0f3c403f13000800f10c3303ccc3cc3000300c030f00c3fc3030f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc0f333fccc03330c0ccf0333cccc30fe33cf800fe300fbc3c203f0bcfc230cf83cfe
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 1211044477
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3303f83c2cf08c33030b002cc08f0c00c0c0c03c70c2
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 1214244477
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30cccf3303f83c2cf08c33030b002cc08f0c00c0c0c03c70c2
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 2497444477
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f303c400200c000c3033002
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 3777452477
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c4030303000d
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 3777460477
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0cdc008c3300c40f100c0c30303000d
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 3777468477
noncomputable def c2026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f3003400200c0c0c03c7002
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2026t⟩
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  decide +kernel
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 3777476477
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3303cc3f3003700200c0c0c03c4033
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 3777492477
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c4030303000d
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 3777508477
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c03330cc0f3003400200c0c0c03c7002
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 3777532477
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f700230cc0f100c0c30303003d
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 3777540477
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c3c303033c31
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc3333f7cfdc00bc33
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 3777556477
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c4030303003d
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 3777580477
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfc008c3303c4030303003d
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 3777588477
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0833dc0080f100c0c0c3c3003d
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f30fcc333c30b3c230ccf33
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 5076644477
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038c3303c40303033002
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 8897444477
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33033f302c308c333c300f100c03303033002
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 10177460477
noncomputable def c2037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33033c3cd00340cdc0080310cc4cf000c0c3030300f1
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2037t⟩
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  decide +kernel
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 10177492477
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc333ccf0c2c00b302cf080f13c303313fc00300cc0cf030303cd
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 10177508477
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10f34c0c00c0cf03fc0f0c
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccc0f30fcc033cc0b0c2cf08c33
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 10177540477
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f433103c4cf13033c0c00c3c3033c3c31
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0cc0cff3f43fd3cf7f3d33f7002
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 10177588477
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10ff4c0c00c0cf03fc0f0c
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccc0f30fccc33c3083c2cf08333
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 11457444477
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f330cf3c200ccf33cc0b0020c08f0c00c0c0c03c70c2
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 15297444477
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cc0ff03c40303033002
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
