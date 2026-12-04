import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1891M : Machine 4 := unpackMachine4 16266255217
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc200083c2cf08cf1f3c40f100c3030c3c4c0d
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03330cfc33cf38fce033b0ce0f3bfce
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 16458255217
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ff00380ce0f38c0d00080f100c303033c43c2
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 16522255217
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00cc03f03383c200383ce0008cf13034c3100c303003c40c2
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 16586255217
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fcc0ff3000cc00ce00f3800f300f08300d0000800f1000c0c0300c3c4000e
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 2) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 15373455217
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20f38cf100c303003c4c0d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 15379855217
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0fce003fc03c20c0343f0d00f380cf1003c430f130fc00030300c00f3033fc03ff1
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 15383055217
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc00ff00f380cc200f080fce0ffc430f10cfc40f31000c0c030003c4300d
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 15578255217
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc00c300f0c03ce0003800ce0000c0f020000803020c3c40030300c000f10c03403c2
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 15642255217
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c200f3803c30c3c4300d000c0c030003c40f02
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 15770255217
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1003c430f1033c4c3f0000c0c03003cc0cff0
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00f0c0fc3003fc03ce0fc340f0200f080fce
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15834255217
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03433f10ffc400f1000c0c03003cc430f1
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0fc303cfc0fce0330803c200f3803c3
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15898255217
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c200f3803c30c3c4300d000c0c030003c40f02
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15962255217
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0343c0d0c3c43cf10ffc4c3f033fc0cc30000c0c03033cc000f1
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc0f0300f0c0fc303f38000303c0803c200f380c03
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 16218255217
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002cc3c4300d0c00800f1000c0c030cc0c430f1
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3083f02cfc0b33020f00b3c020cc080f02
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ce3033830cecc338030e00f08c00ecc038c30e
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc3f3300fcc0f3300cc033330ccc03f3
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 16282255217
noncomputable def c1905tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc01b68b80e8806da2e00000194c09d1580036a18c56000da840000db471a8c560001034065800040d745600010362b4000018000000000600cb400001800000000ca0406580036a1
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1cda4a5180e8b6929467463494a518007525294603a3494a51a318d2529467463294a5180074a5294603a3294a518000525273a8c6201b68b80004a5273a0000da49cea318ca52946
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999441943086) c1905tll c1905tlr
noncomputable def c1905trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8c63294a32c00752528cb03a3294a32e31880035b7001d294a32dd18ca528cb03a2000d6de3188db4946000c000d65c0e88db49468c62da4a5180070db4946746236d2519d1880035b7
noncomputable def c1905trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x746201b634e318806d8d3001c01b634dd188db48cb8c6236d232c0e8806d8d3001c36d232dd18b6928cb8c62da4a32c00736928cb7463494a32e318d2528cb03a2da4a32c0e88db48cb
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62497564875) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999498717510) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x36d1b49525294a401b40018000), (unpackWindows 9 3 5 0x463174620744007462b7456032c0030000), c1905t⟩
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tll.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlr.values = true := by
  decide +kernel
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999441943086) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trl.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trr.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62497564875) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999498717510) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 16602255217
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3003fc03c200f3803f30c3c4300d000c0c030003c40f02
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15581455217
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0803ce03c0c30f1000c0c030003c4300d
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 15645455217
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03ce03c0c03c30c3c4300d000c0c030003c403c2
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 15773455217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c4cff0003c430f1330c0cf30000c0c030030c0c3f0
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03f380f03003fc03c20c0343c0d0fc3403ce
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 15837455217
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c0f0333c0c330000c0c030330c0cf30
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c400f10c3c433310c0c40c310f0c43f31
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33800c200f08330d0ffc4300d0f0343f0d
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0c3f003fc0f0300f380fce00c0c003f
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 15901455217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c200f380f030c3c4300d000c0c030003c40c02
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 15965455217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc400f10c3c43cf133cc0c3f0000c0c030330c0cff0
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0c0303c0c00ff00f380fce0f0343f0d00f080003
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 16157455217
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc00ff00f0803ce03f3833f10ffc400f1000c0c0300c3c4300d
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 16221455217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c2fcf0b300d00f0833c20c3c730f1000c0c030003c4300d
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03ffff33003fcc0ff0fccf3f3330f3bc3ce03cccff33
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 16477455217
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0f33003fc03ce0fc3403c203f383ff10c3c40cf133fc00030300c0c3f0003c4300d
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 16541455217
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc00ff03f3803c200f380f330c03433f10ffc400f1000c0c0300c3c40cc2
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 16605455217
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0c3c43ff10c034cff0000c0c03030fc000f1
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0ff3003fc0cf300f380fce03ccc03f3
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 15395855397
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20ff833f03c4cf100c30303330c0d
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 15466255217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c0df0083c2c3c4cf100c303003c7cf1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffffec00c0ff0ffb3fef0f8cfef3f8ffe
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 15530255217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20f0b3c20308c0df00b0c233c40f1c3c403100c303030c7cf1
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cffefff803f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 15594255217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2000bc020f08cf1f3c40f100c3030c3c4c0d
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffffe000f0030ffb3fef0f8cfef3f8ffe
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 15658255217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c0df0083c2c3c4cf100c303003c7cf1
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffffe000f0030ffb3fef0f8cfef3f8ffe
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 15850255217
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bcf13037c02f0c40f100c303030c4cf1
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ffbffec00fcfef0f80fe33f83fe
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 15914255217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c0d3008cf100c303003c7cf1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffec00c3fef0f8cfef3f8ffe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 15978255217
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3037c020f080f133c4c3100c3030f0c7cf1
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fc0fff00c03f30ffffec00c3fe33fbcfe3ff8c03
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 16170255217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c23037c02cf0b0f133c4c3100c303003c7cf1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3ffbffec0cfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 16234255217
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08c0d300bc02c3c4cf100c303003c7cf1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcffefffb033f3f83feff0bc3e33fb3fe
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 16298255217
noncomputable def c1928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f0083c2cf08cf1f3c40f100c3030c3c4c0d
noncomputable def c1928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03330cfc33cff8ffe33fbcfe0ffbffe
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  decide +kernel
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 16490255217
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffffec0cc3fe33fbcfe3ff83c23037c0233c4030c0c00f1f3c7c3e
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 16554255217
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2f30bc0233083c2f3c70f133c4c3100c303003c4c0d
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccffefffb03f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 15405455217
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff80fff037cf130340f100c303033c43c2
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 15411855277
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e000103406780038a133d0d5c6970000000328100011bcca04cf4006d5d033d0d5b57400000e3799800000000600cf400001800000b8de660cf40071a5c
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc000de5c00346f37977a28000db19e8a0dab6c67a28b6adb180005e65302000c01c6ef8067ae3744d019eb6ae2840678e3744d00000194c080033571bbe
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27797403809) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb8dc71bc6f36ae201c5ab6806d5b5636ac0018000), (unpackWindows 4 3 5 0x19e67a00030000), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27797403809) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 15411855297
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350b7d5720cd40df55c8935037d57200000df589800000000600cd40000180935000006000002df5898
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x449a00010340003eb1281019a00010364d4556f954335001be5524d4006f954335155be5500000003281
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530857670088) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194c080668df5445019ab7d51151268df542d449a000de84066beab7a1449afaade85126adf542d
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a24faadafc0033eb16976a24000dafda89556fab6000c01bead9a89006fab6000d55bead80030003697
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90329858) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514648481) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5bea37d5f58d56f00defaac0018000), (unpackWindows 7 3 5 0xd44912680cd935066a00030000), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530857670088) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90329858) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514648481) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 15411855477
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67800040d33d001c6b90000000328100011ccca04cf400775ac00000000600cf40000180000038e6660cf4006d5d4
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x347337977a2a000db19e858003bde000c000de5de858003bb6019e38e5134000006530200019994c080030071cbe
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783084193) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe398e6601c40018000), (unpackWindows 4 3 5 0x19e67a00030000), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783084193) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 15415055277
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23488000c2d0001dbf6e6406880039a101a2000103691c76fd75c0000000ca040000e7db99a47039f5d7291c000374c347039f5d7291c000018000000000600d1400001803470000dd30d1c76fd75c
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68cfb7c758d237edf1b40688073c758d2201cf1b6348f6fdbd18d22000e786348cfb7c6d8d2239f6f4691c76fb6b901a239f6f4691c0e7b6b9a470002dae4d1c0e7b6b93471dbedae4068f6fdbd1
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900869437113) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2348816da62a4697edfb18068816da62000d7edfb18d1a4fb7ec6a4693edfb18d1a5fb7ec6a46801cfb180030073ec6346801cfb180005fb730200000194c080004fb73028e1c00016380034fb7ec6
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x376fd8dfa469dbee2dc0030e7d8dfa46839ee2de91a000b8b7346839ee2dcd1a76fb8b7000c000e25e3874fb7df68e1d7edf7da348df6da628d233db6988068df6da628e1c01cf7d8d1a000b8b7
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28134791778) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28151872629) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b7e8e7dedf639eefdbcfb700e6002c0018000), (unpackWindows 8 3 5 0xa47068e291a1a348d2203440030000), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900869437113) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28134791778) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28151872629) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 15415055497
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x347002ed8f58c600bb65d000039eea64000000328101a2000103406880039a1c3d60000a070c60005bec8e180016fb0d1c00037cc00000000600d14000018063180016fb19788000281
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30003897000c39ee35d8cb8000897000c01cf71a387800058fc32e000225e3878005dae632e001771800000653028e1802ed9740688073c6d00013dd4c0b0cb8005dc6
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3351685871197) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7b00e600140018000), (unpackWindows 10 3 5 0xd1c6197632e0346387c70cc318c6300030000), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3351685871197) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 15613455217
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0803fe03f0c30f1000c0c030003c4300d
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 15805455217
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f10c3c4c3f0000c0c03003cc0cff0
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc03fe0c0343f0d00f080ffe
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 15869455217
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff03f0c0f3f00ff80cc200f080ffe0ffc430f10cfc40f31000c0c030003c4300d
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 15933455217
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3003fc03c200ff803c30c3c4300d000c0c030003c40f02
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 15997455217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff10c03400f10c3c43cf133cc0c3f0000c0c030330c0cff0
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0f0303f0c00ff03ff800030fc3403c200ff80c03
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 16637455217
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0803fe03fcc30f1000c0c030003c4300d
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 15434263217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2303400233080f100c303130c70f1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0ce3f0800e0338003
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 16074263217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x203080cd0034c0dc334c3103c403100c0c30c0c70f1
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cc03fc0fc00e033b3c233083c23f0b0ce
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 15379863217
noncomputable def c1945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4c310cc73313cc003100c0330ccc3031
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0334c0d0c3730d3fc400d33c43f1cfc700d
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1945tll c1945tlr
noncomputable def c1945trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc20338cc20f0b3c23f340c233343cdcf370c2
noncomputable def c1945trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33f0f3b3ce00ff33f
noncomputable def c1945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1945trl c1945trr
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1945t⟩
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tll.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tlr.values = true := by
  decide +kernel
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945trl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945trl.values = true := by
  decide +kernel
theorem c1945trr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945trr.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1945trl c1945trr (by decide +kernel) c1945trl_closed c1945trr_closed
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 15466263217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc02330bcc203c70f100c303130c4c0d
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00f03f03fc0fe3f0bfc230fb0fe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 16106263217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c2c334c0d0337c02c3c4c3103c403100c0c30c0c400d
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc3fb033c0fffc230fb3c2f3083c23f080fe
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 15411863217
noncomputable def c1948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4ff000c03f0cfc0031
noncomputable def c1948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc33700dcfc4ff10034c0d
noncomputable def c1948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1948tll c1948tlr
noncomputable def c1948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0f0b3c23f0b0c2cf34fcd0308cc2
noncomputable def c1948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0ffb3fe00fc0ff
noncomputable def c1948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1948trl c1948trr
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1948t⟩
theorem c1948tll_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tll.values = true := by
  decide +kernel
theorem c1948tlr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tlr.values = true := by
  decide +kernel
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1948tll c1948tlr (by decide +kernel) c1948tll_closed c1948tlr_closed
theorem c1948trl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948trl.values = true := by
  decide +kernel
theorem c1948trr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948trr.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1948trl c1948trr (by decide +kernel) c1948trl_closed c1948trr_closed
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 15424671217
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08003303700200c00f1c3c43c2
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 15507871217
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f130c43313cc73303cc0c3000c30300cc0031
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34002c334ccd0f3430d3c3400d0fc4ff130340cd
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc380ce003b00e0c383c2cf080c20c0b302c308fc2
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff0cfc0ffc3fc0c30f0c0030f3b3ce0c0c03f
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 15539871217
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c403130c73f000c0cf00fc0ff0
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34c0d0fc73f13fc4ccd
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1951tll c1951tlr
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fcff800303ff0fec0f80fecf080c2c3083c23f083fe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 15552671217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc2000c002c00b0f100c00f130343c2
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 15616671217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08003303700200c00f1c3c43c2
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 15763871217
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c313cc40f10cc333000c303030c0f30
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308fcdc00b30203370cd3fc4c0d3c34ccd
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cec03830ecf08fc2003b30e
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0c0c0c30f0c33f
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 15773471217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66be917a933540000c08066800050d019afc4943406681117a9335517d23600000003281000000006000003f12180335400222600006243281
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6aad48be98c0036243697000117e246daab222fa63335517e2d29aa3000040300012194c08003222fc36000d48bf0d80030003697
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x117e22fa3f127d220446917a22f0011890c0018000), (unpackWindows 4 3 5 0x19a66a80030000), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 15789471217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08c0df037002c3c4cf100c303003c7cf1
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3ffbffeff083fecff8003
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 15795871217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3034ccdcfc4cf10fc4ff103c73f03fc0cf000c30300fc30f1
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff000c3fecff80ff03f8fc2c0f83c23f37002cf0b0fe
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 15827871217
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc73303cc0c3000c30300cc0031
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc080c23334fcdc008f0d0334ff1c3c4cf130370cd
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3cecc380cec33800ec03b3c233083c23f0830e
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0c0c0c30f0c33f
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 15859871217
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c703130c73f000c0cf00fc0ff0
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34c0d0fc73f13fc4ccd
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3f0b03e03f83c2030b0c2330b3c2
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcff800300fc0ff
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 15872671217
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc2000c002c00b0f100c00f130343c2
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 15955871217
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4c313cc40f10cc333000c303030c0f30
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b002cc0b0c2c334ccd3034f0d0334fcd
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1961tll c1961tlr
noncomputable def c1961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c3cecf38003cc380ce003b00e0c3b0ce
noncomputable def c1961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff00ff03fcc0c0c30f0c33f
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trl.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961trr.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 15987871217
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c73f000c0cf00fc0ff0
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3cd3f34ccdcfc4ff130343cd
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1962tll c1962tlr
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f300c03f03fc0030ffb3fe03fb3c23f0b03ec3fb003
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 16067871217
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00cc0ff3f083c2cf0800ec334c0d03340f100c0c30c3c7002
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 16071071217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb00230340cdc3340f1c3c403100c0c3030c400d
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0ce00cc03f3f0800ec3083c2cf080ce
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 16074271217
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fcfc20f0b3c2003800203370cdc3c403030c00f13037002
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 16077471217
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00cc0ff3f083c2cf0800ec334c0d03340f100c0c30c3c7002
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 16083871217
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0334300dcc03400cd003c700f1000c300300c0c0c0f1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff0033003ff00ff0cf0b33c200f0b03c230f08000e
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 16087071217
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d40cf2b65ea3000c8e97a8c000f4955678000cb1019f9cf2b2400072bca9900015cf2a640000003281000000006014648000180019e0001434000673ca99
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f27e739cf133d40000c08067d739cf17c9f5ce73c4067e739cf17c9fcae73c40678339cf1019e00673c5f278019cf1019fcae73c5f278339cf1
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27891686641) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd5ce78f8cf95739e3e000dcae78f80030339e3e33e40ce78f8067e79592a000d9e578f946d000060e00015e54c08000679530233d40646c69eab0019e3e
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3673c7d733e59cf1f5ccf9033c7d7000d5cf1f5ccf9573c7d77aac0031f1c00372bc7d733e59ce78f9ea30000483000c000de5c003033c7d7
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 913546814) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x673cae780cf395e6739ae720ce795c8019cf2a00300018000), (unpackWindows 7 3 5 0xf558cf900cf33d4f5180030000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27891686641) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 913546814) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 16090271217
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03303fcfc20f0b3c2003800203370cdc3c403030c00f13037002
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 16093471217
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fc00ecf08fc200cf00203370cdc3c403030c00f130343c2
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 16099871217
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00cc0ff3f083c2cf0803ec334c0d03340f100c0c30c3c7002
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 16103071217
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300230340cdc3340f100c0c3030c70f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fc0fecf08fc200fb0fe
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 16106271217
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3370f100c0c3003c4c0d
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc03e0f0b3c23f08033
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 16109471217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc3340f100c0c30f0c30f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ccc3303fc03e0f0b3c23f0b03e
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 16115871217
noncomputable def c1975tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c0c3003c0cf0
noncomputable def c1975tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334ff1c3c43f1cfc4c0d
noncomputable def c1975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1975tll c1975tlr
noncomputable def c1975trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8fc200f83c2cf34fcdc00b3c2
noncomputable def c1975trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc033c3f83fecff80ff
noncomputable def c1975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1975trl c1975trr
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1975t⟩
theorem c1975tll_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tll.values = true := by
  decide +kernel
theorem c1975tlr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tlr.values = true := by
  decide +kernel
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1975tll c1975tlr (by decide +kernel) c1975tll_closed c1975tlr_closed
theorem c1975trl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trl.values = true := by
  decide +kernel
theorem c1975trr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975trr.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1975trl c1975trr (by decide +kernel) c1975trl_closed c1975trr_closed
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 16119071217
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff00cc0ff3f083c2cf0803ec334c0d03340f100c0c30c3c7002
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 16122271217
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080cdc33700203c70f100c0c3030c4c0d
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03300fc0ff00f80fe0f0b3c23f0b0fe
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 16147871217
noncomputable def c1978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c313cc40f10cc333000c303030c0f30
noncomputable def c1978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308fcdc00b30203370cd3fc4c0d3c34ccd
noncomputable def c1978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1978tll c1978tlr
noncomputable def c1978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf380cec3383cec03830ecf08fc2003b30e
noncomputable def c1978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0ccc0f30fcc33f
noncomputable def c1978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1978trl c1978trr
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1978t⟩
theorem c1978tll_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tll.values = true := by
  decide +kernel
theorem c1978tlr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tlr.values = true := by
  decide +kernel
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1978tll c1978tlr (by decide +kernel) c1978tll_closed c1978tlr_closed
theorem c1978trl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978trl.values = true := by
  decide +kernel
theorem c1978trr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978trr.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1978trl c1978trr (by decide +kernel) c1978trl_closed c1978trr_closed
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 16179871217
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd3fc43f1cfc4c0d03c4ff030c43f000c0cf0cfc30f1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3fe00cf0ffc3fb03e03fb3c2c0083c23f083fe
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 16192671217
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc033cf08fc2c0cf002300b0f100c00f130343c2
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 16256671217
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cffc200cfc33cf0b0020f0b0f100c00f13034fc2
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 16403871217
noncomputable def c1982tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3c03f0cfc33303cc0c3000c30300cc00f0
noncomputable def c1982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34f0d03370cdcfc4ff1c3c4cf10fc4c0d
noncomputable def c1982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1982tll c1982tlr
noncomputable def c1982trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b00e0c3b30ecf08fc2cc0b0c20f0800e
noncomputable def c1982trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc33f03ff0ff03cc3f3cf380330ccc03f
noncomputable def c1982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1982trl c1982trr
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1982t⟩
theorem c1982tll_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tll.values = true := by
  decide +kernel
theorem c1982tlr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tlr.values = true := by
  decide +kernel
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1982tll c1982tlr (by decide +kernel) c1982tll_closed c1982tlr_closed
theorem c1982trl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982trl.values = true := by
  decide +kernel
theorem c1982trr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982trr.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1982trl c1982trr (by decide +kernel) c1982trl_closed c1982trr_closed
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 16435871217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3034ccdcfc70f10fc4ff13fc03f0cfc30f000c00f033c00f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00cc3fecff80ff03f8fc2c0f83c23f37002cf0b0fe
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 16448671217
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c23f08033303700200c00f1c3c43c2
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 16531871217
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c313cc40f10cc333000c303030c0f30
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308fcdc00b30203370cd3fc4c0d3c34ccd
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b30e033b0ce003b00e0f0b3c23f0830e
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcc03f00cc33303cc33f
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 16563871217
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34c0dcfc4ff133370f130c40f1cfc003033c03f03fc03f1
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc03fcff803303ff0fec0f80fecf080c2c3083c23f083fe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 16595871217
noncomputable def c1987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4c313cc40f10cc333000c303030c0f30
noncomputable def c1987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b002cc0b0c2c334ccd3034f0d0334fcd
noncomputable def c1987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1987tll c1987tlr
noncomputable def c1987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccf0ce0f3b3ce0c3b30e3f0800ec0380ce
noncomputable def c1987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3fcc03fc3cc3f3cfcc33f
noncomputable def c1987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1987trl c1987trr
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1987t⟩
theorem c1987tll_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tll.values = true := by
  decide +kernel
theorem c1987tlr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tlr.values = true := by
  decide +kernel
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1987tll c1987tlr (by decide +kernel) c1987tll_closed c1987tlr_closed
theorem c1987trl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trl.values = true := by
  decide +kernel
theorem c1987trr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987trr.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1987trl c1987trr (by decide +kernel) c1987trl_closed c1987trr_closed
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 16627871217
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c73f000c0cf00fc0ff0
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08fcdc0083cd3fc4c0d33373cd
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1988tll c1988tlr
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303fc0f3cff8033c3f8fc2c0f80fe0ffb0f3
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 15424679217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc2c00c0ff30343c200c00f1c3c73c2
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 15507879217
noncomputable def c1990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c43313cc40f13cc003100c0330ccc0c31
noncomputable def c1990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd030b0cd33343cd0c34f0d3fc400d30340cd
noncomputable def c1990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1990tll c1990tlr
noncomputable def c1990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0f3ce000f003033b0ce0f0b3c23f083ce
noncomputable def c1990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fc30c3c3cf0c33f
noncomputable def c1990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1990trl c1990trr
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1990t⟩
theorem c1990tll_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tll.values = true := by
  decide +kernel
theorem c1990tlr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tlr.values = true := by
  decide +kernel
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1990tll c1990tlr (by decide +kernel) c1990tll_closed c1990tlr_closed
theorem c1990trl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990trl.values = true := by
  decide +kernel
theorem c1990trr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990trr.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1990trl c1990trr (by decide +kernel) c1990trl_closed c1990trr_closed
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 15539879217
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34c0dcfc4ff133370f130c40f13fc00300fc33f000c43f1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff00300fc0ff0ff80fec3fb3c2c3083c23f0b3fe
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 15552679217
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f08003c00c0020f0b0f100c00f130373c2
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 15616679217
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc2000f00330343c200c00f1c3c73c2
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 15763879217
noncomputable def c1994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c4f3103c733000c0c300cc0f30
noncomputable def c1994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccd3f340cd3fc4c0d3c370cd
noncomputable def c1994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1994tll c1994tlr
noncomputable def c1994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0c3ce3f080cec33b3ce
noncomputable def c1994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c1994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c1994trl c1994trr
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1994t⟩
theorem c1994tll_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tll.values = true := by
  decide +kernel
theorem c1994tlr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tlr.values = true := by
  decide +kernel
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1994tll c1994tlr (by decide +kernel) c1994tll_closed c1994tlr_closed
theorem c1994trl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994trl.values = true := by
  decide +kernel
theorem c1994trr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994trr.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c1994trl c1994trr (by decide +kernel) c1994trl_closed c1994trr_closed
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 15773479217
noncomputable def c1995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc430310f0c433310f0c03330000c03030030c03f30
noncomputable def c1995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334330d0fc3400cd0ffc4300d0c3c43cf10cfc43c0d
noncomputable def c1995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1995tll c1995tlr
noncomputable def c1995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0c030330c0c0f0303f38c003003380cce00f38cc03
noncomputable def c1995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cfc0f3f003fc003f3330cc3c333f0c0c3f
noncomputable def c1995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c1995trl c1995trr
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1995t⟩
theorem c1995tll_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tll.values = true := by
  decide +kernel
theorem c1995tlr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tlr.values = true := by
  decide +kernel
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1995tll c1995tlr (by decide +kernel) c1995tll_closed c1995tlr_closed
theorem c1995trl_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trl.values = true := by
  decide +kernel
theorem c1995trr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995trr.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c1995trl c1995trr (by decide +kernel) c1995trl_closed c1995trr_closed
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 2) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 15795879217
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd3334c0dcfc4ff103370f130c40f1cfc003030c03f03fc03f1
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff00300fc0ff0ff80fec3fb3c23f343c23f0b3fe
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 15805479217
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3400cd0cfc43ff10c0343031003c40f30000c030300fcc00cf1
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff33f0c003f03cfc03c330f0c0ffe00f0800fe3000c0fc3
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 2) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 15827879217
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c303ff0030f080cecc0c0f13034c3100c03303cc4f0d
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
