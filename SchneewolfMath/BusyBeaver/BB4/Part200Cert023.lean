import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1904M : Machine 4 := unpackMachine4 838383437
noncomputable def c1904tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c6201b62d24f8806d8b4b3e201b62d1327806d8b47c62000e2d231880038b4059e01b62d24f880038b48c62000163009900037944c9e0001630000000018093d6000060231580001807c620001632cf880038b4
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2cd6b5f5000b0dad7d40264d6b5f52318b5ad8b4b3e2d6b62d1f18b5ad8b4026436b5f50167b5ad8b48c6236b62d1327b5ad8b4b3e236b62d13278dad8b4059e36b62d24f88dad8b47c6236b62d24f8b5ad8b4
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758803124) c1904tll c1904tlr
noncomputable def c1904trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c6236b5b16cf88dad6c57c6236b5b141678dad6c58c6201b5b153278dad6c593e236b5b16cf8806d6c5002cd6b5af64f8806d6c5026401b5af532780036ad7c62000dab631880036ad0264d6b5af5f18806d6c5
noncomputable def c1904trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36a74830000d6d6c980000ca74830012019647800000653820000d6d4e08004b5b591e0012d6b6b26318b5ad6c5001236b6b26cf8b5ad6c5059ed6b5b164f8b5ad6c57c62d6b5b1400035adad9
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316329543365) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd6d5ad68dad00da01940018000), (unpackWindows 10 3 5 0xb01328c62f8c6cf8c9f1059e993c0048000), c1904t⟩
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tll.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tlr.values = true := by
  decide +kernel
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758803124) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trl.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904trr.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316329543365) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 2) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 838391437
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb30fdc03c430fd00fcbc0fcc03f0c0fccc0f000303c0c0303c003f000f1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 838255457
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb300dcc3c4300d00fcb00f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 838271457
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cc0ff3ccf38f00e0cf3830f3300c8f0f1cc034c0fc000c3c030003c403f2
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 838295457
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb300d003c700f100fc83031303f3c0fc300f00030000f3003cf00f33031
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc0cec0338c0ce0cf380ff3
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 838303457
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce03fcf300d00fc800ce0c0c400f1000c0003c303f0c00d
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 838335457
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30313c0f0c0fcf03f3003c000c0f030000f3c03c
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2cc3f403f2c0fcb303dfc0c400f1c03c430fd
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cefc33833ceccf3bc0ce0033b00ce30338f0ce
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 838343457
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c7c0fc0c0c4c03c000c0003cc00f0c0fc
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c3f2f0fc803f2003c700f1cc0f703f2
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1911tll c1911tlr
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cecc338c0cef033830ce0cf380ff3
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 838375457
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fc833ce003c40030303f3303d
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 838383457
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fdcc0f40ff10ffc4c0fd003c40ffc33ff003fc000c0c0fc30ff033f1
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f38cffd0fff733fd30ff433fd03ff73ffd
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 838391457
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc800cec0fcb303d00fc8c3f2003c7c0fc0c0c7003c000c0003c303f300f1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff30ffcccff3f3fcf3ff303fccf3cefcf3833ce3033bc0ceccf3b0ff3
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 838247477
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03bc3f20c03b03f2cc3c403f230fcb00f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 8518247497
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f13c3c4f03200cf0c33c000c3c030300f0c0fc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf03fcf300f0c33c30f30cf3b33cecc0cf30f3
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 21318247497
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3303f0cf380ff3003c40030303f003f2
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 838255537
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f383cd03c43f10fc83fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 838263537
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f380f203343cd0fc80f1cff0031c0f003033c0ff0c3f000d
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 838271537
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fc0fc0ff000c00f033c003c
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f383f203c43f10f340ce
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 838295537
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc80f10f34ccec3f303cccf0cf000c03303fc33fc
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 838303537
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33338fce03c80f10f343f2cff333cc3f0ff000c0cf0c0f0331
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 838311537
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3ce3c38cce3f383320fc8ff133c43f10f34c0e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 838335537
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30fc33f0ff000c0cf00fc303c
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383fd3ff00f10fc43f2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 838343537
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fccff3c313fc3ff000c0cf0f3c303c
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccef338fce3ff7ffd33f7cfd0ff43f2
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 838351537
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 838375537
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc83f10ff4ccecff303cc3f03f000c0cf03fc00f1
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 838383537
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fcc3f20fc43fd333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 838391537
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 838399537
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff43f2333b0fccff0ff000c0cf0c0f00f1
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 838247557
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f38fce0fc83f13fc4cce03c43fccff00fc00c303cc3f0cf1
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 8518247577
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf33383f23fc8fce03c70fccff303c00c0330ccf0cf2
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 9798247577
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f383f33fc8cf20fc8cce03c73fc0cc733c00c303cc3f00f2
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 21318247577
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33383f23fc8fce0fc73fc03c703c00c03f0c3f0cf2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 22598247577
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffccce0fc8ff23f380f10fc70fc00c303ccff0cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 838247597
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fcb3fc03c4cf103f30fc00c3030c0f03fc
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff33f3bfce333bcce0f38cf3
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 841455237
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cf3803f2c0fc8c3f2c03c4c0cd000c3000c003c7c0cd
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 841455337
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff33033403f200f3800f10c3c4000c000c0c030c003000cd
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 841455437
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fcbc0cdc0334c0cd00fc800f1c03c4003c000c03030c00f000cd
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3ce0cf3b33cefcf38cff3
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 841455457
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20033b03f2f033403f230fcb00f1000343031000c3003c003c4c0cd
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3ce0cf3b33cefcf38cff3
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 841455537
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff000f1c0ff300fc00ff00ffcc00f00ff033fc003f0000c0c0f030fc000fc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03fcc33ce00fc80ff203f38c3cd03f34c0cd03fc43ff100f34cfcd
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 841463217
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334c00df0034c0cd003c700f1000c00031c00c7000d
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33bc3f20c33b30ce00fcb03f2c03c8c0f2f03c8c3f2
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccc3f3f0fcc33f3fcf3803f30cf3b33ce3cf3b03f3
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcfcc0ff3c3fcfcff3
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 8521471217
noncomputable def c1943tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x192896faac88c985beab2000896faac84ca25beab2132616faac8000000006000003efa18000125beab2192616faac8
noncomputable def c1943tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ca2fbeab21328befaac864a2fbeab223263efaac80012fbeab213263efaac86498fbeab20008befaac8
noncomputable def c1943tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416077417160) c1943tllll c1943tlllr
noncomputable def c1943tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17d57094099000361502657d0d8564c9000061594640000a04000000328100017d0ca065190000615
noncomputable def c1943tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93257d571140005f55c4502657d571164c95f5563d93257d55ec41195f557b194657d55ec65195f5563d
noncomputable def c1943tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41170589617) c1943tllrl c1943tllrr
noncomputable def c1943tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526782947969) c1943tlll c1943tllr
noncomputable def c1943tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251900b7675061557dfba658555f7ee9046402dd9d658500b7ee994657d571164c500b7ee9061402dfba64c555f7ee9
noncomputable def c1943tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c98fbe9439326000050e4c985be94380000065382946557dd9d592600003828c980000e080006865382
noncomputable def c1943tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75520505461) c1943tlrll c1943tlrlr
noncomputable def c1943tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64985bf6eaa3260005baa4c985bf6ea93260005baa8ca20002478004806591e0013a1964799260005baa
noncomputable def c1943tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x30fbf6ea99263efdbaa8c98fbf6eaa32c16fdbaa00305bf6ea932c16fdbaa64b05bf6ea93263efdbaa
noncomputable def c1943tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415406341034) c1943tlrrl c1943tlrrr
noncomputable def c1943tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728858556702) c1943tlrl c1943tlrr
noncomputable def c1943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75530329157) c1943tll c1943tlr
noncomputable def c1943trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23266aafbca0013aabef293266aafbca6499aabef299288005bca64b0fbf6eaa32c3efdbaa4ca20016f2a3288005bca
noncomputable def c1943trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64b05be955800c16fa5564cb05be955992616fa5564ca3aabef29928eaafbca8ca3aabef2a32616fa556
noncomputable def c1943trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2393570250) c1943trlll c1943trllr
noncomputable def c1943trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ca2001657a32c3efa5568c98001657932c3efa5566498fbe955a3263efa5560030fbe955992c3efa556
noncomputable def c1943trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64a25bf657800896fd95e4ca25bf6579928eaaf95e8ca2001657a3266aaf95e4ca3aabe57a328eaaf95e
noncomputable def c1943trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728858577246) c1943trlrl c1943trlrr
noncomputable def c1943trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417016939862) c1943trll c1943trlr
noncomputable def c1943trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x464001e2cc00055f7d279324001e2ce328befd95e0022fbf6579328befd95e64a2fbf65780000ca7483
noncomputable def c1943trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x946557de2ce4c955f78b3046557de2ce51900b78b3026402de2ce4c900b78b3046402de2cc09955f78b3
noncomputable def c1943trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549331556531) c1943trrll c1943trrlr
noncomputable def c1943trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x157df51c11900b7d47946402df51c09900b7d4793257ede2cc1195fb78b394657ede2ce4c900b7d47
noncomputable def c1943trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94657ede38e4c95fb78e304657ede38c0005fb78e3932557df51c11955f7d47946557df51c0995fb78e3
noncomputable def c1943trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41160768839) c1943trrrl c1943trrrr
noncomputable def c1943trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41170991283) c1943trrl c1943trrr
noncomputable def c1943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416077429086) c1943trl c1943trr
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317547269034) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f7e96fd7df45beaafb80b7beabaabf4328065000b7d0c0018000), (unpackWindows 17 3 5 0x465864b0996000c4a3204652648099465164a29944008c64c649899300048000), c1943t⟩
theorem c1943tllll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllll.values = true := by
  decide +kernel
theorem c1943tlllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlllr.values = true := by
  decide +kernel
theorem c1943tlll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416077417160) c1943tllll c1943tlllr (by decide +kernel) c1943tllll_closed c1943tlllr_closed
theorem c1943tllrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllrl.values = true := by
  decide +kernel
theorem c1943tllrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllrr.values = true := by
  decide +kernel
theorem c1943tllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41170589617) c1943tllrl c1943tllrr (by decide +kernel) c1943tllrl_closed c1943tllrr_closed
theorem c1943tll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526782947969) c1943tlll c1943tllr (by decide +kernel) c1943tlll_closed c1943tllr_closed
theorem c1943tlrll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrll.values = true := by
  decide +kernel
theorem c1943tlrlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrlr.values = true := by
  decide +kernel
theorem c1943tlrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75520505461) c1943tlrll c1943tlrlr (by decide +kernel) c1943tlrll_closed c1943tlrlr_closed
theorem c1943tlrrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrrl.values = true := by
  decide +kernel
theorem c1943tlrrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrrr.values = true := by
  decide +kernel
theorem c1943tlrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415406341034) c1943tlrrl c1943tlrrr (by decide +kernel) c1943tlrrl_closed c1943tlrrr_closed
theorem c1943tlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728858556702) c1943tlrl c1943tlrr (by decide +kernel) c1943tlrl_closed c1943tlrr_closed
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75530329157) c1943tll c1943tlr (by decide +kernel) c1943tll_closed c1943tlr_closed
theorem c1943trlll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlll.values = true := by
  decide +kernel
theorem c1943trllr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trllr.values = true := by
  decide +kernel
theorem c1943trll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2393570250) c1943trlll c1943trllr (by decide +kernel) c1943trlll_closed c1943trllr_closed
theorem c1943trlrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlrl.values = true := by
  decide +kernel
theorem c1943trlrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlrr.values = true := by
  decide +kernel
theorem c1943trlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728858577246) c1943trlrl c1943trlrr (by decide +kernel) c1943trlrl_closed c1943trlrr_closed
theorem c1943trl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417016939862) c1943trll c1943trlr (by decide +kernel) c1943trll_closed c1943trlr_closed
theorem c1943trrll_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrll.values = true := by
  decide +kernel
theorem c1943trrlr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrlr.values = true := by
  decide +kernel
theorem c1943trrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549331556531) c1943trrll c1943trrlr (by decide +kernel) c1943trrll_closed c1943trrlr_closed
theorem c1943trrrl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrrl.values = true := by
  decide +kernel
theorem c1943trrrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrrr.values = true := by
  decide +kernel
theorem c1943trrr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41160768839) c1943trrrl c1943trrrr (by decide +kernel) c1943trrrl_closed c1943trrrr_closed
theorem c1943trr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41170991283) c1943trrl c1943trrr (by decide +kernel) c1943trrl_closed c1943trrr_closed
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416077429086) c1943trl c1943trr (by decide +kernel) c1943trl_closed c1943trr_closed
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317547269034) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 21321471217
noncomputable def c1944tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c50000281e4a25beeb218ae16fbac8c2b85beeb2132896fbac80000000060000496fbac800225beeb2232896fbac8
noncomputable def c1944tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x995f75c4504657dd58f65195f7563d00017dd711409900036150000000ca065190000615572400018540005f75c25
noncomputable def c1944tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549331526273) c1944tlll c1944tllr
noncomputable def c1944tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2326000038293157dd5fc41855f757f196157dd5fc418500b7e6d94657dd71155c95f75c45931402df9b658500b7e6d
noncomputable def c1944tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23266eafbaa4c980016eaa3260005baa4c99babeeab928800091e00000194e09326000050e8ca20002478004806591e
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3927210722178) c1944tlrl c1944tlrr
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75530460229) c1944tll c1944tlr
noncomputable def c1944trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x132c16fb556e4a20016f2a32616fb55600305bed5593288005bca4cb1babeeaa32c6eafbaae4b1babeeaa3288005bca
noncomputable def c1944trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3928eeaf95e0023babe579328eeaf95e8ca3babe5798ae000595ee4b05bed559328800595e8ca2001657b0ae000595e
noncomputable def c1944trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417016943958) c1944trll c1944trlr
noncomputable def c1944trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x251955f78b3946402de2cc09955f78b3046557de2cc09900b78b30464001e2ce51900078b35724001e2cc11900b78b3
noncomputable def c1944trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x572557de38c11955f78e3946557de38c00055f78e3046402df71e51900b7dc7572402df71c09955f78e3
noncomputable def c1944trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41071377863) c1944trrl c1944trrr
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13268099) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3337288618) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2df602defbaeeaf00ca00140018000), (unpackWindows 21 3 5 0x615c62b9c96232c26580030ae4a51902320265c946328a651002319313264b0a061526280048000), c1944t⟩
theorem c1944tlll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlll.values = true := by
  decide +kernel
theorem c1944tllr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tllr.values = true := by
  decide +kernel
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549331526273) c1944tlll c1944tllr (by decide +kernel) c1944tlll_closed c1944tllr_closed
theorem c1944tlrl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlrl.values = true := by
  decide +kernel
theorem c1944tlrr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlrr.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3927210722178) c1944tlrl c1944tlrr (by decide +kernel) c1944tlrl_closed c1944tlrr_closed
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75530460229) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trll.values = true := by
  decide +kernel
theorem c1944trlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trlr.values = true := by
  decide +kernel
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417016943958) c1944trll c1944trlr (by decide +kernel) c1944trll_closed c1944trlr_closed
theorem c1944trrl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trrl.values = true := by
  decide +kernel
theorem c1944trrr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trrr.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41071377863) c1944trrl c1944trrr (by decide +kernel) c1944trrl_closed c1944trrr_closed
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13268099) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3337288618) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 2121479217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ceccf3b03f230fcbc3f230337c0cd000c000f1c03c403f2
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3fcf380ff3c3fcc3ff3
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 8521479217
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f00f3833ce03fcc00cd3033400f1000c0c0300c3c403f2
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 14921479217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f20cf3b03f2f033403f230fc800cdc033400f1000c03030c03c4c0cd
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcffccfff3fffcccff3f3fcc0ff33cf3bf3cec3fcc3ff3
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 21321479217
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f340fcd303340ff10ffc403cd003c40ff033fc003f0000c0c0f030fc033f1
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ff003ff00ffc0ffc3fce03fcc33ce00fc80ff203f3b003f
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 841495217
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fcb0cdcf34ccecc340f1c03433000c0c303cc00cd
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 841503217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc034f3100c003130c40f1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383f2c3373cd03c80ce
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 8521511217
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3338f320fc8fcecf3730dc3340f100c0330c034c32
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 21321511217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f383f30fc8c323cc8ccec33700dcc340f100c03f00fc73cd
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 841535237
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcbc0fdc03f4c0fd00fcb30f1c03c430f1cc0300030300c0300c003c400fd
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc3cec0f38c3ce0cf380ff3
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 841535337
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff3003f4c0fd00fc8300ccc030000c000c030303003000f1
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 841535357
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303f403f20cf3800f1000c33030cc030c03d
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 2) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 841535377
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c8c0fdf03f4c0f2c00c400f1000c33030cc033c03d
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cfccf3f3fcfcff0ce3003bc00e3c33833ce
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 841535437
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff300fc833ce3c3f430fdcc3f7f0fd003c4f03cfc0f3f030000c0f030cc0f0c0fd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 841535457
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380ff300fc830cecc33800f1300f7303c000c330303c0c4c0fd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 841535537
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc30ff033fcccff3303c303f00ff0000c033f00ffc330fc
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff300fc80ff20cf38c3fd03ff40ff1cfff000f1303f4cffd
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 841535557
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fc833ce003c40030cc0f0c0fd
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 841535577
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcbc0fdc03f4c0fd00fcb003dc03c4003dcc0f000300c0c0303c003c400fd
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcf3b33ce3cf3bc0cec0338c0ce0cf380ff3
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 841543217
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f700f1000f4f031000c03031cc0c400f1
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c3f2f0fc803f2cc0f4c0fdf03f703f2
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1962tll c1962tlr
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cecc338c0cef033830ce0cf380ff3
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 8521551217
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1963tll c1963tlr
noncomputable def c1963trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc3b300e0cc3b330eccfc83ff2cf3c803f20cfcb3ff2
noncomputable def c1963trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c1963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1963trl c1963trr
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963trl_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963trl.values = true := by
  decide +kernel
theorem c1963trr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963trr.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1963trl c1963trr (by decide +kernel) c1963trl_closed c1963trr_closed
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
