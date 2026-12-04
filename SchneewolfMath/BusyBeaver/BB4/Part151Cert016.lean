import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c1873M : Machine 4 := unpackMachine4 21889516677
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff00830303c403030f00cd
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 21953516677
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0c20c0c0cd00c0c3c03c7c02
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 22017516677
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0c0c300fc0cd00c0c3c03c7c02
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 22145516677
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfff02f30830303c40cd00c0c3c3cf3c02
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 22209516677
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30bc02fc0830303c4f3c00c4f3000c0c3030f00cd
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 22273516677
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc003fc0bcc20c0c0cd0008f3c00c0c3c03c7c02
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 22337516677
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3080030c0c0cdf008f3c00c0c3c03c7f02
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 22465516677
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3cdf00833330f00f100c0cf03fc00cd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 22529516677
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf10334f3c00c0c3cf0f3f3c
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc333f00bf02f308c3f
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 22593516677
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc333330bcc230fc0cdf008f3c00c0c3c03c7f02
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 22657516677
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f0ccccf3f0fff023337c0203c403030f0f3c0337cc2
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 22849516677
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfff02f30833303c40cd00c0c3c3cf3c02
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 22913516677
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f030bcc20ccc0cdf008f3c00c0c3c03c7f02
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 22977516677
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03cffc20ccc3f3fc080cdf008f3c00c0c3c03c7cc2
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 21774372677
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40ff10c3c7f3fc003c4f0f10cff3f03c00ff0303c000c003f03c0f0f3fc
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ffc03ffc338c03f0c0fff0020c33bf0fd0c3f4f0fd3c008f0ce
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 21806372677
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fff03f3c3f4f0023c3f800f103fc4303c000c003f00cff000fd
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 21953588677
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03083c20c0c0fd00c0c3c03c7c02
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 22145588677
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfffc2f3083c20c0c0fdf008f3c00c0c3c03c7f02
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 22209588677
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fc3c2fc0bcc2ff080fd00c40f130f003030c0f303cf3c02
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 22273588677
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0c0cc3fff0bcc20f08003f0080fd0008f3c00c0c3c03c7f02
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 22337588677
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f000c3c2ff08303fc080fdf008f3c00c0c3c03c7cc2
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 22465588677
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33330fc3fdf0083c230f00f100c0cf03fc00fd
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 22593588677
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfffc20f08fc20ccccc2f00bf0203c403030f0f3c03f7cc2
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 22849588677
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfffc2f3083c20ccc0fdf008f3c00c0c3c03c7f02
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 22913588677
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3fff0bcc20f08333fc080fdf008f3c00c0c3c03c40c2
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 22977588677
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0ccc3c2ff080f3fc080fdf008f3c00c0c3c03c7cc2
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 21889596677
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0083c303c403030f00fd
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 22145596677
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfffc2fc0bcc20f0c0f103f4c3c00c03303cf3c02
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 22209596677
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fc0fd0ff7c0230f033100c0cf03fc00f1
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 22273596677
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3fff0bf02f308003f0080fd0008f3c00c0c3c03c4302
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 22337596677
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c0ffc2000c3c3fc080fdf008f3c00c0c3c03c7cc2
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 22657596677
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff03f43fd00c0c3c03c7c02
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 22913596677
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3fff0bcc20f08333fc080fdf008f3c00c0c3c03c40c2
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 22977596677
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0083f303c403030f00fd
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 23172644677
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0c2033830303c4c0200c003c30f3c02
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 23428644677
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0203c4c02f00833c00c003c30f0f3c
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfc0ce0308cc2f308303
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 23812644677
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308f02fc08c02c3c4cf1f3c7c02
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f338333cccf0ce330bcc20338cce
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 24068644677
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fcf0cf030fc00cf0303cfc0f0c33c300f3ccf0000f3c0f0000c3c030033c3c03c
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c20c30b30c2fc00b30023c00800c2fcfc403f13cfc4f0f1ff3f000f1fc3c43002
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccefc3380cce0c33bf30e00338f0cefc03bfcc23c03b3cc2033083cc23f308f30e
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ff0cfc033f30cfc333f3c0ffc03f0c0fc003fff3380333300fff03f
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 24132644677
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0203c4c02f00833c00c003c30f0f3c
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfc0ce0308cc2f308333
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 23047852677
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080ce03c403030f000d
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 23047860677
noncomputable def c1913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0cdf0080ce00c40f100c0c3030f000d
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  decide +kernel
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 23047892677
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080ce03c403030f000d
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 23047900677
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c3f0f3400d0337c020cc4c3c00c4cf000c0c303fc00f1
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 23047932677
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f7c0203380f100c0c3030f003d
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 23047940677
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c3c3030f3c31
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30fc0ce33f7cfdf00b0ce
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 23047972677
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f1cff0ffc33f3cfc0ff3ffc
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc0f40fd3fc7ff100f70fd
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f3bfce30fcccef0380cec33bcce
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 23047980677
noncomputable def c1919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080ce03c403030f003d
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  decide +kernel
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 23435044677
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380ce000c00200c0c3c03c7c02
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 24075044677
noncomputable def c1921t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f000ccf0333c038f0020003800ce0000800f100fc4303c000c000f00c3f3c002
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1921t⟩
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  decide +kernel
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 24139044677
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380ce00cc00200c0c3c03c7c02
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 23182244677
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033830300ffc0200c0c3c03c40c2
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 23438244677
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc0ce0c0cc3f030bc02fc08f3c00c0c3c03c7cc2
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 23822244677
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2f00bf02030bf3c03c7c3c00c0c3c3cf0cf1
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33f00ff03f333bcce0cccc3f
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 24142244677
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc0ce0cccc3f030bc02fc08f3c00c0c3c03c7cc2
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 23060644677
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfff02f3080ce3cf00f100c033030f3c02
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 23063852677
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3f0f37c02303833103c4c3c00c0cf003f000d
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 23063860677
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30fc3cd00340cdf0080310cc4cf000c0c3030f00f1
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 23063868677
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f37c02033833100c0cf030f00f1
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 23063892677
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0ce30ffcc2f00bf02ff080f13cf03313fc00300cc0cf030f03cd
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 23063900677
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3cdf0080ce30f033100c0cf03fc00f1
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 23063932677
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf40f1f3f033130f4c3cf0f0cf000c3c30f3c0cfc
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcccef0380cef338ffdfff7cfdfcf4cfd0ff7c02
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 23063940677
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f433103c4cf130f3c3c00c3c3033c3c31
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0ce333bccef3f43fd3cf7f3d33f7c02
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 23063956677
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3cef0080ce30fc33103c4ff000c0cf030f03fd
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 23063972677
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d0cc4cfc3ff00f13cf0ff030f0cf000c00f00fc00fc
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff33bf0e033bfcef03bfc2303bf020ff7c02f308f0e
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 23063980677
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d0cc40f10fc4f3c33f0ff000c0cf030f0ffc
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f033bcceff3bfc2f03bf020ff7c02f30bf0e
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 23451044677
noncomputable def c1938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3080ce000fc020c08f3c00c0c3c03c7f02
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  decide +kernel
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 24091044677
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083f1000bc023cf0cfc00c00f030f00f1
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f033803330ffc0ef30800e303bf0e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 24155044677
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3080ce00cfc020c08f3c00c0c3c03c7f02
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 23198244677
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f033830303c403030f3c02
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 23454244677
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcc2033830303c7c0200c0c3c3cf3f02
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 23838244677
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308cf1f00bf023cf3f3c00c0c3cf0f00f1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3330338ccef338c3f
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 24094244677
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fff0ef30bc0e033bc0203c43f13cf003003c0c3c33f3f02
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 24158244677
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffcc2033833303c7c0200c0c3c3cf3f02
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 23076644677
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403030f3c02
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 23079852677
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0df008cfef3c40f133c4c3c00c3030f0f0c0d
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 23079860677
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fec334c0d0337c02c3c703103c4c3c00c0c3000c400d
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 23079900677
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff0080fe033400d30343cd0cc4c3c00c4cf000c0c303fc00f1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 23079908677
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccd33c7cf13034c31f0c4c3c00c3c30f0f00f1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03f8cfef3f833e3cf8c3ef00803ef0fbf3e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 23079932677
noncomputable def c1951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbcfdf008cfef0f40f130f4c3c00c3c30f0f0cfd
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1951t⟩
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  decide +kernel
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 23079940677
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbcfdf008cfef0f40f130f4c3c00c3c30f0c4cfd
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23079948677
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080fe03c403030f0c3d
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 23079972677
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc03f0cfc00c3c3030f3cfc
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fe33fbcfef008c3ef0f4cfdf3f7c3e
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 23079980677
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0fc4c3df0f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbffef00bc3e0ff4ffdfff40fe
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 23079988677
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080fe03c403030f0c3d
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 23083044677
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f80fe03c403030f3c02
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 23086244677
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403030f3c02
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 23092644677
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe30fc0fef00bc3ef3f8ffc03c4c3c00c03f033f03f1
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 23095860677
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd003700d3fc43f1cfc7ff103c7cfc00c4c3c00c0c3033f30f1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f80fec3fbcfef008fcdff343cd3337ccdcf37c3e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 23095868677
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4ccdf3c43f13fc7cfc03c7c3c00c0c3c33f0cf1
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3fc3f8cfef3fb03ef0fbfcd0f34fcdf0080fe
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 23095900677
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc430d0cc4ffc00c40f13cf0ff030f0f3000c0c3033c0cfc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3fbf3e03fbffeff0bf02f308fcd33343cdf00bc3e
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 23095908677
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0fe30fc33ef30bc3efcfbc020fc4ccd33f003030f0f3c03c7f02
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 23095932677
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f133f4cfc00c0c3cf0f3cfc
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3e3ff7ffdf0080fe
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 23095940677
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd33f3c3100c3c3030f00f1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3e3ff7ffdf0080fe
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 23095948677
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02f0f80fe03c43f100c0c3c33f0cfd
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 23095956677
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02f0f8cfd0ff4ffd3ff00f100c0c3c33f03f1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 23095972677
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f030f03fc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3f8ffefff80fe3ff7c02f0f8cfe
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 23095980677
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff3fbffef0f8ffdf0080fe33f40f10fc4cfc00c0c3c3ff03fd
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 23095988677
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0ffbffe03fbc02f0fbcfe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 23227044677
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083f1f008ffc00c0c3c33f00f1
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffe0c0c3fe03f8cfef3f8ffe
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 23483044677
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0fe0f0bfc20c0fc02fc08f3c00c0c3c03c7cc2
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 23867044677
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cf13fc7c02f3f3ffc00c0c3cf0f00f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff833330fc3fe03f8cfef3f8ffe
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 24123044677
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c20fc7c02fc08cfc3ff0c3c00c00f03cf00f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcffefff833333fbcfef0fbf3e03f83fe
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 24187044677
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0fe0f0bfc20ccfc02fc08f3c00c0c3c03c7cc2
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 23486244677
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0fef30bfc20f0c0f1f008c3c00c03303cf3f02
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 23806244677
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccfffffbcfe0ff83f3f0f80f1f008cfc00c0c3c3ff00fe
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 24126244677
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10fc4cfc00c03f030f0ffc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ffffe03fbcfe0ff83f3
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 24190244677
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33ffffef3f83fe0fcfc3e0fc7c023ff003030f0cfc03c40fe
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 24449452677
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fc3c3f0080c300fc00d0334c3c00c003c03c4c02
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 24449460677
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc0cdf0083c300c40f100c0c3030f000d
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 24449476677
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0c003030c03f03340f10034c3c00c0c3000c7c02
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 24449492677
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c3fc0bcc230fc0f10334c3c00c03303cf3c02
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 24449508677
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3ff30bfc2f008302fc08003
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 24449516677
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c0c3c330fc0cd00c0c3c03c7c02
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 24449532677
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c0c3c03c7c02
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 24449540677
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c40f100c3c3030f0c3d
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ffff7c020f0c0ff
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 24449556677
noncomputable def c1988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c0c3c03c7c02
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  decide +kernel
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 24532644677
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c3f3080ce30fc0f1f008c3c00c03303cf3f02
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 24548644677
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330ffc0200c0c3c03c40fe
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 24564644677
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c330fc3fe03fbcfefffbc0203c43f133f00300fc0c3c3ff3c3e
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 24705444677
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3c3f30bfc230fc0f1f008c3c00c03303cf3f02
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 24769460677
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0cc3f0f3400d0337c020cc4c3c00c4cf000c0c303fc00f1
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 24769492677
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c0cc4ff000c033033c0c3c
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfffc2f00bf02f3083c3
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 24769508677
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3ff30bfc2f008302fc08003
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 24769540677
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c7c3d33f4c3cf0c4cf000c3c303fc0331
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ffff7c020f0c0ff
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 24769588677
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f0f0bfc2f00bf02f308303
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 24833444677
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f000fcc2ff083c30c08002f008f3c00c0c3c03c7f02
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 25089460677
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd33340cdc337ccd00340f1c3c4c3c00c0c3000c700d
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3f0083f33fcc0ff
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 25089476677
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3ff37ccd3f37c02f0340f1c3c4c3c00c3c3030c4ccd
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff3cfccff3c0ff0ff
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 25089540677
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffdf0c40f100c3c3030f3c3d
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 25089556677
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffdf0080f100c0c3c33f4c3f
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 25348644677
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc0cff333fc30ff3c0fc00ff3c3fc3c0f3c03c0c0f00ff0000c0c030300f0c0fc
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc338f0cecc038f002fc00830ce03fc430f1cc3c73ffcf3ff03ffc003c73002
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff3ccfcc03f30cfccf3f3cc3ccffce0c3cc3fceccf38f3cecff38f0f3
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ffcc3ffc0ff0c3fc03ff003ff303f3c0ffc03f3ffccc03f0c0fcc0ff
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 25355044677
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558000302d738000246800045232812af40966bc0000000328101572cd6fa4abb82596ac2aee0965ad0002800058c000000006000003e29180000af8a5630abb82595d4
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5dda004b3ad7ae0012cf30000033e25c00280067af5dd6004b3ad7758012d665dda004b59aebd000094a5eb8001b8f8abd00cfe46bb74000252800019f1483
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22978436390) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x96400919f1019ef8a40030000), (unpackWindows 8 3 5 0x5eb855e8abbaeed5dd602ac0028000), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22978436390) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 25358244677
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf380ff13c008f0ce0cff03ffc000c00ff00c0f000f1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc00fff03ffc3ff3ffcfc03f3c3cc03f33cfcc303f
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 25364644677
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc080f10fc7c023cf0cfc00c03f030f0ffc
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceff0bc0efc3bfce
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 25371044677
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02f30800203c43f1f008f3c33f03f000c00f030f0ffc
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00cc3f330fff0ef33bc0e0038c0e3c3bfce
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 25374244677
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc080f10fc7c023cf0cfc00c03f030f0ffc
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceff0bc0efc3bfce
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 25387044677
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83f1f00bc3e33f0ffc00c03f030f00f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 25390244677
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef3f80f10fc7c0233f3cfc00c03f030f0ffc
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 25396644677
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c02
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 25403044677
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc20f0bc0203c43f1fc08f3c33f03f000c00f030f0ffc
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0ccc3f330fc3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 25406244677
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10fc4cfc00c03f030f0ffc
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3ff3fbffe0fcc0ff
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 25419044677
noncomputable def c2014tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x267e5a6b7499f020add2b7c082b7445f969add00159351240000000c00014000b0c0054cd449117c03ab74
noncomputable def c2014tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x229a975f898a681d7e25fae075f89526a5d7e24546975f510000031404000d2450115139d7d4549a075f89
noncomputable def c2014tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186803448692) c2014tlll c2014tllr
noncomputable def c2014tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2298002082454006693a29800205a454969999854696543614b0001809468000e1a15119350d9fac00163a
noncomputable def c2014tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1fad6962a6ae29699a594996962a68a65a58a9ab880826969a20169a5ab8805a6969a20209a5a68a5a6696
noncomputable def c2014tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 136029675650) c2014tlrl c2014tlrr
noncomputable def c2014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 136073142153) c2014tll c2014tlr
noncomputable def c2014trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2964d170004cd240c001934903000193345e29a9962a68a68258a99fae0962a6526a658a99fae9962a6
noncomputable def c2014trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x229a09697f7eb5a5a5fc54609697f526825a5fd49969697f005969651d150039d6b1515a5a5fe29969697f
noncomputable def c2014trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335647535) c2014trll c2014trlr
noncomputable def c2014trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b8a5a5d9bae2020766d1525a5d9b9a2969766dfae99697f151a65a5fd49a99697f8a6a65a5fe688081d9b
noncomputable def c2014trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xadf96996bd17e5a65af99f96996be67c0825af99f01696beb7c05a5af45f02096beb7c0825af
noncomputable def c2014trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 75095188911) c2014trrl c2014trrr
noncomputable def c2014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 136063838591) c2014trl c2014trr
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88483652262) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x969a658255a5020a5901619300e64d4cd006000), (unpackWindows 12 2 6 0x7eb8a6526ae29a2adf99f45f454151005000), c2014t⟩
theorem c2014tlll_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlll.values = true := by
  decide +kernel
theorem c2014tllr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tllr.values = true := by
  decide +kernel
theorem c2014tll_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186803448692) c2014tlll c2014tllr (by decide +kernel) c2014tlll_closed c2014tllr_closed
theorem c2014tlrl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlrl.values = true := by
  decide +kernel
theorem c2014tlrr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlrr.values = true := by
  decide +kernel
theorem c2014tlr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 136029675650) c2014tlrl c2014tlrr (by decide +kernel) c2014tlrl_closed c2014tlrr_closed
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 136073142153) c2014tll c2014tlr (by decide +kernel) c2014tll_closed c2014tlr_closed
theorem c2014trll_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trll.values = true := by
  decide +kernel
theorem c2014trlr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trlr.values = true := by
  decide +kernel
theorem c2014trl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335647535) c2014trll c2014trlr (by decide +kernel) c2014trll_closed c2014trlr_closed
theorem c2014trrl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trrl.values = true := by
  decide +kernel
theorem c2014trrr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trrr.values = true := by
  decide +kernel
theorem c2014trr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 75095188911) c2014trrl c2014trrr (by decide +kernel) c2014trrl_closed c2014trrr_closed
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 136063838591) c2014trl c2014trr (by decide +kernel) c2014trl_closed c2014trr_closed
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88483652262) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 25428644677
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0203c43f1f008cfc00c0c3c3cf0ffc
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceff0bc0efc3bfce
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 25435044677
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30bfc2000bc02fc08ffc03c4f3c00c0c3c33f03f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc0330fccc3ffc3bcce303bc0e3c3bfce
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 25438244677
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0203c43f1f008cfc00c0c3c3cf0ffc
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceff0bc0efc3bfce
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 25444644677
noncomputable def c2018tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf336ceed0b5cc1b3bb4cdf306ceed0b5ccdb3bb4000b36bea90b5c8006bb400000000600002800058c000a66bea9337c8010bb4
noncomputable def c2018tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9bb66dccebe6e000210ab9b820dccebe6e083733805a80cdcbe0000d7a4a040558000302ae6e000206805ab66dcbe
noncomputable def c2018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2018tll c2018tlr
noncomputable def c2018trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337c80106df000b06cdb5c002cdb36d72d720041b7c000366d797000066bd20c0004daf48300000335e5c00280066af
noncomputable def c2018trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bb66d9e7be6e083679c05ab66d9e7ae6ed9b679c05a820d9e7cdf306cdb7cb5ccdb36dfcdf336cdb7eb9b820d9e7
noncomputable def c2018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780813416159) c2018trl c2018trr
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271614192846) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26d9c1b3002136bccd7b66d041a03340030000), (unpackWindows 7 3 5 0x19be4b5cdf37ae6e02d40028000), c2018t⟩
theorem c2018tll_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tll.values = true := by
  decide +kernel
theorem c2018tlr_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tlr.values = true := by
  decide +kernel
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2018tll c2018tlr (by decide +kernel) c2018tll_closed c2018tlr_closed
theorem c2018trl_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018trl.values = true := by
  decide +kernel
theorem c2018trr_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018trr.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780813416159) c2018trl c2018trr (by decide +kernel) c2018trl_closed c2018trr_closed
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271614192846) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 25451044677
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe0fc7c02f0f8ffc00c0c3c33f00f1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 25454244677
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff33c3f8f3fe3fff800f103fc433fc000c0303c0fff0f002
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 2) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 25460644677
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffffef0fbcfe0fcc0f10fc4cfc00c0c3c3ff3c02
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 25467044677
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bfc2f00bf02f308ffc03c4f3c00c0c3c33f03f1
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3330fccc3f0ff8ffefcf8cfef3fbffe
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 25470244677
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3ffff83f303ffc3e0fc7c023ff003030f0cfc03c7cfe
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 25473444677
noncomputable def c2024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0ccc3c2ff083f3030bc02fc08f3c00c0c3c03c7cc2
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2024t⟩
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  decide +kernel
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 446588677
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330ccf2f337c32f3c80f13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 510588677
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3430dcc340f100c3c3030f30f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f03e330c0f23337ccdf0cb0f2
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 20488196677
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x4d538000037150000000003281000005ad71281015380001b8d8015350001b4c4000a90000b8c84d538000002814d5350000b4c44d5380000b8b80000002d6b8b8000050000048c0000000000180aa705000001800152700000180000050016b8b00000502d6b4c4
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xe0016b5c72a71600000daf000ac0000b5c7aa70e0000058f000a90016bc2e2a6a900000c6e015320000058f000a900000382aa6a900171ae1000a900371ae1015380000bb2d000a90000391d00005001716252a6a900171ae1aa6a900000c2e
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 47650581) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1b02d6b0016b0000b00000), (unpackWindows 9 4 5 0x4d538015384d53501535aa6a92a6a9000a90000500000), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 3) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 3) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 3) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 47650581) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 20494596677
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd03fc4f0cd0fff0303c0cff000f10ffc0f3f003fc0f0f0000c3f0300cfc0fff0
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fcffcef00fcf0ce0ff34f0323cf3bc0ff
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 2) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 20520196677
noncomputable def c2029tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xa90036b8d0000a906f6b8d000005dad6b4c400000dad6b8b80000502d6b4c4000a90000b8c80000506d6b8b000005ded6b8b0000050000048c00000000001800152700000180000050016b8b00000002d6b8b8
noncomputable def c2029tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5ded71625015390000bb2d000050017162500000dad71715000a90000391d0000506d716250000000003281000005ad712810153906f7b8d8015390001b8d8015390037b8d801539def7b8d80000002d71715
noncomputable def c2029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 729590184144) c2029tll c2029tlr
noncomputable def c2029trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2a7360001bdaf2a7360037bdaf015320000058f000a906d6bcae000a9ded6bcae2a73600000daf000a9def71a65000a900000382000a900371a650153906f6bb2d01539def6bb2d000a906f71a65000a90016bcae
noncomputable def c2029trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x153406f7b5c701534def7b5c7000acdef6b5c7015340001b5c7015340037b5c70000eded6b5c7000ac0036b5c70000e0016b5c72a736def7bdaf000ac0000b5c70000e06d6b5c7000ac06f6b5c7
noncomputable def c2029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 746800440393135) c2029trl c2029trr
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23334560906029) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xdef7b06f7b0037b0001bdef6b06f6b0036bded6b06d6bdad6b02d6b0016b0000b00000), (unpackWindows 4 4 5 0x1539000a90000500000), c2029t⟩
theorem c2029tll_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029tll.values = true := by
  decide +kernel
theorem c2029tlr_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029tlr.values = true := by
  decide +kernel
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 729590184144) c2029tll c2029tlr (by decide +kernel) c2029tll_closed c2029tlr_closed
theorem c2029trl_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029trl.values = true := by
  decide +kernel
theorem c2029trr_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029trr.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 746800440393135) c2029trl c2029trr (by decide +kernel) c2029trl_closed c2029trr_closed
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 3) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23334560906029) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 24705796677
noncomputable def c2030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30ccf2f337c32f3c80f13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2030t⟩
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  decide +kernel
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 1812677
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbccd03c4ccdf0c833c3cf0c3c00c3c30f0f3f3c
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 78628677
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30ff0e030f30ef0c830e3c3bccdc3c4ccd30f0030f0c003c03c4c32
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 142628677
noncomputable def c2033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c0c30f0c3cf0
noncomputable def c2033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc3c400d0334ccd
noncomputable def c2033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2033tll c2033tlr
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0ff0ecc38f0e030ff32ccc8f32f0cbfcd00cb0320cc830e
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tll_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tll.values = true := by
  decide +kernel
theorem c2033tlr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tlr.values = true := by
  decide +kernel
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2033tll c2033tlr (by decide +kernel) c2033tll_closed c2033tlr_closed
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 398628677
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cfc03ff00c0f030f0000c3f0300ccc03cf0
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc303cc8330e3030cf0320333403cd03f340332
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 718628677
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f33c3830ecc3bf0ef3370f13334c3c00c3c3003c7c32
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 782628677
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c4c0d3334c3100c3c3030f00f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3803303cf30e003b00e0c38f0e
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 846628677
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c3c3030f30f1
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 1038628677
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc38c0f303f34f03203cc8303c003c433f0000c3f0300ffc0f0cd
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 1102628677
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf1f0f0cfc00c3c3030f3cfc
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e3337ccdf0c8f0e
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 1166628677
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c80f13337ccdf0f0cfc00c3c3030f3cfc
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e0fc8ff2ffc8f0e
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 1310628677
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4fcf1003c4f33cfccf00cf1fc0f3c3300c0f00330000c3f03030cc0333c
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3cc3bf30e0f03cf0f2fc3c8f0323c337f0cdfc0c8330e
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
