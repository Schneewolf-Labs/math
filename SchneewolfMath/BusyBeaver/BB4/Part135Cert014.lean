import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1872M : Machine 4 := unpackMachine4 20542659537
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7ffcf0040c13fc03fc00c0cf00fc0ffc
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3e03fccfffff4332f3f43fd3ff4c3e
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 20542659557
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7ffcf0040c13fc03fc00c0cf00fc0ffc
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3e03fccfffff4332f3f43fd3ff4c3e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 21822659217
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f07c3d33f7c0100c0cf03fc00c1
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e3ff7ffd0ccbc3e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 23230659217
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c30ff00cc8f03e00ff8f03d0c3f7f001000c030f00030403fd
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 23294659217
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c30ff00cc8f03e00ff8f03d0c3f7f001000c030f00030403fd
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 23486659217
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f40cc1fcf07ffc10f3c3f001000c00f300c3c000c1
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc03fe03f0c30ff00cc8f03e0c3f43cfd00ff4ff3e
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 23614659217
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbeee0001ce577d8004bc5000001b6a740004e39a9d002a000d6d4000000320105560001634003c671ca0000000006000038003690aad60000806fbb8000711
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xddf738cef16abb8091dcdddf6e8cef14155ce33bc55df738cef1777d9233bc50556e8cef141559233bc55df6003af1777d800ebc55df648cef1577dba33bc5
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3813259889605) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5df6003a37b77d800e8de055600122b800012338d6000138ce35800ac6715e500000190e0aabbc671dcdaaee0747736fbb81d1dcdbeef19c77340004e28382
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaef19c67befbbc6719ef002b19c66beabb81d19efbeee07467bf77dce338de000119c500c155ce338de5df6e8ce37b77dba338de5df738ce37800a80919af
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91731736798) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3280147652045) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2719ba33246719c40e88091001c00100018000), (unpackWindows 7 3 5 0x1bbed77ddf77aaee00541558000), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3813259889605) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91731736798) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3280147652045) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 23678659217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00304f03d3f0f7fc01000c030f0fc007ff01
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0300c0f0303f0c03fe00cc8f03e3f0f80003
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0xf0c0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 23998659217
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33ff03ff8f03e00ff80ff300ff4f03d0c3f7f001000c030f0003040332
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 24126659217
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaad719c729400a80035b5000001b6a74155ce2958dbeee0001c44000246da9d0001148c806ab580002010000000c8040038003690000000006000004e29180000f148da40155800058d
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16bcce33bc5cdf738cef1737dba33bc5ddf648cef156bcba33bc5ddf6e8cef1777d800ebc55af248cef1777d8004bc5beee0001ce737d8004bc5cdf6003af1737d9233bc5
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2891068853) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcdf6003a37b77d800e8de000048ce35815580048ae055738ce2b80004e338d600000190e0979bc671dcdbeef19c773579b81d1dcd5e6e0247736fbb8091dcdbeee07477340002464382
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x179bc6719efbeef19c67bd79b81d19ef002b19c66beab5c6719e7beee07467bf77dce338de000119c520d6bcce338decdf6e8ce37b77dba338decdf738ce37800a80919af
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1562489600222) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3813341871045) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9c66e8cc919c67103a202440074e290009148c0018000), (unpackWindows 9 3 5 0x6efbcdf6b5e6fbbaf37002a0aaeab58000), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2891068853) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1562489600222) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3813341871045) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 24318659217
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc30ff00cc8f03e00ff8f03d0c3f7f001000c030f00030403fd
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 24766659217
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdfcf7fc1f0f4cfd0307c01fc04cf000c03303fc3cc1
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcf3efcf8c3efff4332f0f83c3
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 25406659217
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff43c1f0f4cfd3fc3c0100c0cf00fc00c1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0f83f3fff433230f80ff
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 69067297
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338f32fff4332cccbf32
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 261067297
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef338f32fff4332cccbf32
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 773067297
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70c10ff73fdc030c0100c0cf0f3c00c1
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c038ccef33bf320ccb3323cc800e
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 901067297
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff700c00c0cf0f3c00c1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f33803330cff320ccb3323cc8cce
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 1093067297
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff700c00c0cf0f3c00c1
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338f32fff4332cccbf32
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 1157067297
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3043fdcff4c0cf033cf000c0cf0c0300c1
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf2333bcce03cb0f2ccc8f32fcc8cf2
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 261067397
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc0300c100c0cf0f3c30c1
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300ccceccc8f32fccbcce
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 389067397
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c3323338003c0300c100c0cf000303fd
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 453067397
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc0ff033c3cf00fc3f3003c3c3000c3030ccc30f0
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc100f7cc10f04fc1cf300c1c03330cc330cc1
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c83320ff4ffdf0f4cfdf3f7ffd
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0ffce300fc03333bcce0c38f0efc38fce
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 901067397
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cce30cc0c100c0cf0c0303fd
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1029067397
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccc300ccc330ff000c00f033c300c
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccccce0f043fd0cc8fce
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 261067497
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03f338003c00ff320ccb3323cc8cce
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 389067497
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff403c00c0cf0f3c303c
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cccef338f32fff4332cccbf32
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 517067497
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c038ccef33bf320ccb3323cc800e
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 901067497
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff703c00c0cf0f3c00c1
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30cff320ccb3323cc8cce
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 1157067497
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70c10ff73fd00f303c00c0cf0f3c00c1
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c338ccef33bf320ccb3323cc80ce
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 133067597
noncomputable def c1901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc303c0fc33f03fc30f033c3c3000c303003c3cf0
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dc3f73c13f07fc13307cc1cff00c1c3043c1
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1901tll c1901tlr
noncomputable def c1901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0eccc8f32fccbffd30cb3fdf3f43fd3ff4332
noncomputable def c1901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ffce330fcc3333bccecc38f0efc38fce
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1901t⟩
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tll.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tlr.values = true := by
  decide +kernel
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trl.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901trr.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 389067597
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30ff4332333833cccf0cf000c0330c0f00c1
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 773067597
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c03f0cfc00f000c3030f0c30f0
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff043c13f04cc1c3f33fc0307cc1
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0ccbc0e0c3bffd33f7cfd0ff7c32
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcffce333bcce3f38cf3
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 1029067597
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff0ff000c0cf00fc303c
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcccce0f043fd0cc8fce
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 8267217
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff70c1c0f4cfdf3c300100c3c3033c00c1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef338f32fccbc0ef0c83323ff7ffd30cb332
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 11467217
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33b00e3038cceccc8f3200cb0320ccbf32
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 1294667217
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338f320ccb332fcc8ffd0ff73fd030403033c3cf0c307ffd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 2638667217
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 2702667217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 2766667217
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 2830667217
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f333bcce000cf32fcc833200cb032ccc8c0e
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 2958667217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce303bc0ef33b3323ccb032fff40320ccbf32
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 3022667217
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc3040fdc3f7cfd
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cccec038c0ef03bcce
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 3086667217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f3338c0ef03bcce3cc8332ccc8c3200cb032f0cbf32
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 3150667217
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304cf000c0c30f0c3cf0
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bf32303b33230cbc320cc8f32
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc03f33b003300c00f
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 3278667217
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 3342667217
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fd03040013004cf000c0c30f3c30c1
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fcce3038cce00cff32003b332c0c83323ccb00e
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 3406667217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3338c0ef03bcce3cc8332cccb032fff403230cbf32
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 3470667217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd03f70fdcff40010304cf000c0c30f3c30c1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ff33b03330cff32303b332c0c83323cc8cce
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 3598667217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 3662667217
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc100040c1c307cf03fc3c3000c0c3033c3ff0
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40fdc3f7fc1cf04fc100f4cfd
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef03830ecc38f32fcc8332c0c8c32ccc8c0e
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3cfcf00fc0cc0f3f338fceff3b0f3
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 3790667217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032fff4032cff70fd0ff4ffdc3040010304cf000c0c30f3c00fd
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fcf3c03f3cfc0ccccef33bf32ccc8f323038cf3
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 3918667217
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0033ccbf3200c8332ccc8c0e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 3982667217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 4046667217
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0033ccbf3200c8332ccc8c0e
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 4110667217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cccef3380033ccbf3200c8332ccc8c0e
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 4238667217
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00ff038ccef338f32fcc8332fff4032ccc8c0e
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 4302667217
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc3040fdc3f7cfd
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cccec038c0ef03bcce
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 4366667217
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdc307cf00307c3000c0c3033c00fd
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce303bc0ef33b3323ccbc3200c8c320ccbf32
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 4430667217
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f300fc03c03cccef33bf32ccc8f32303b003
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 4558667217
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333ccbf3200c8332ccc8c0e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 4622667217
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd03f70fdcff4c010304cf000c0c30f3c30c1
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f333bcce00cc00ec038f320ccb332fcc8c0e
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 4686667217
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03ccce303bc0ef33b3323cc8c32fff40320ccbf32
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 4750667217
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fccec0ccc33fcc8c0e0ccb3323cc8cce
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 4878667217
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333ccbf3200c8332ccc8c0e
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 4942667217
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f304ff0ffc0cf000c0c30f3c00c1
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbffd00c83320ff73fdff040fdc3f4ffd
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfce333bcce0f38f0efc3830e0038c0ecc380ce
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0fcf3f3c0cc0f3c3cc00f
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 5070667217
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333200c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc03fcf3003c3cfc0ccccef3380cefcc8c0ec338cf3
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 5198667217
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce000ff320ccb3323cc8cce
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 5262667217
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f333bcce000cf32fcc833200cb032ccc8c0e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 5326667217
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cccef3380033ccbf3200c8332ccc8c0e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 5838667217
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cf033fcc8c0e0ccb3323cc8cce
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 5902667217
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce00cc00eccc8f32fccb00e
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 5966667217
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cccef3380333ccbf3230c8332cccbc0e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 7758667217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7cf00307c3000c0c3033c30c1
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00ff038ccef338f32fcc83323ff7ffdccc8c0e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 7822667217
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce303bc0ef33b3323ccb032fff40320ccbf32
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 7886667217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00ff038ccef338f32fcc8332fff4032ccc8c0e
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 8270667217
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0033038cce300c0fd0ff4cf000c0c300304332
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 8398667217
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7cf00307c3000c0c3033c30c1
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338f32fcc83323ff7ffdccc8c0e
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 8462667217
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf03007c3000c0c3033c30c1
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00ff33bc0e3338033c03bf32003b332fff43323cc8c0e
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 8526667217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef338f32fcc8332fff4c32ccc8c0e
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 8590667217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03f033333bcce30cff32303b332fff43323ccbc0e
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 8910667217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e03f43fd0cc8cf03fc033000c0c303cc00c1
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33ccf3cfcf3333f3b033c3ccff3
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 9038667217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c00e333800303043fd00c0cf03004332
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 9102667217
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdc3f70c103f43fdf0040013004cf000c0c30f3c00c1
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00ff33bc0e3338003c03bf32003b332c0c83323cc8c0e
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 9166667217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fd0304c01f004cf000c0c30f3c30c1
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03fccef038cce000c00ec038f320ccb332fcc8c0e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 9550667217
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c00e333800303043fd00c0cf03004332
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 9678667217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff70fdc3040fd0ff4c01f004cf000c0c30f3c00c1
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fccef038cce00cc00ec038f320ccb332fcc8c0e
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 9742667217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c00e333803303043fd00c0cf03004332
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 9806667217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd0304c01f004cf000c3c30f3c30c1
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fccef038cce00cc00ec038f320ccb332fcc8c0e
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 9870667217
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8ffd0ff73fdfff7c010307cf000c0cf030070c1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00f00cf03330cfc0e333b00efcc800e303bcce
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 10190667217
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03043fd0cc8c0100c0cf03fc0f01
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c0f33f380330ccc3f3
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 10318667217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03fc0e333bcceccc8f3230cbc320ccbf32
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 10382667217
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f3338c0ef03bcce3cc8332ccc8c3200cb032f0cbf32
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 10446667217
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdc307cf00307c3000c0c3033c00fd
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce303bc0ef33b3323ccbc3200c8c320ccbf32
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 10958667217
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03ccce303bc0ef33b3323ccbc32fff4c320ccbf32
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 11022667217
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff4c010304cf000c3c30f3c30c1
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fccef038cce00cff32003b332f0c83323ccb00e
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 11086667217
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bcceccc8f3230cbc320ccbf32
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 11662667217
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f40c1000700133c003030c3c30f3c30c1
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03f00fccef038ccec00ff32ccc8f32f0c8032c0c8c320cc8c0e
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 11726667217
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00f00ff33b003300ff32303b332c0c83323cc8cce
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 11982667217
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f403d30f40fdf0040013007c3000c0c3033c00c1
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03c03f0033338003300c00e303bc3200c8c320ccbc0e
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 12238667217
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03f033333bcce30cff32303b332fff43323ccbc0e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 12302667217
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8ffd0ff73fdfff7c010307cf000c0cf030070c1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00f00cf03330cfc0e333b00efcc800e303bcce
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 12366667217
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf3f43fdcff40c1c304cf000c3c30f3c0cfd
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ff33b03330cff32f03b332f0c83323cc8cce
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 14158667217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033ccbf32fff4332ccc8c0e
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 14222667217
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40010304cf000c0c30f3c30c1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bcceccc8f3200cb0320ccbf32
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 14286667217
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033ccbf3200c8332ccc8c0e
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 14350667217
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcce000f003fcc8c0e0ccb3323cc8cce
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 14478667217
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f7cf00307c3000c0c3033c30c1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03ff038ccef338f32fcc83323ff7ffdccc8c0e
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 14542667217
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc3040fdc3f7cfd
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc003c00cccec038c0ef03bcce
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 14606667217
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0fccce303bc0ef33b3323ccbc32fff4c320ccbf32
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 14670667217
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdf3f70fd33f43fdc307cf00307c3000c0c3033c00fd
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03ff33bc0e333bf32ccc8f32303b003
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 14798667217
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333ccbf32fff4332ccc8c0e
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 14862667217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff4c010304cf000c0c30f3c30c1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f333bcce00cc00ec038f320ccb332fcc8c0e
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 14926667217
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f7cf00307c3000c0c3033c30c1
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03ff038ccef338f32fcc8332fff4c32ccc8c0e
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 14990667217
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c0ffccec0ccc33fcc8c0e0ccb3323cc8cce
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 15118667217
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333ccbf32fff4332ccc8c0e
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 15438667217
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce000c00eccc8f32fccb00e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 15502667217
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fd03040013004cf000c0c30f3c30c1
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0ffcce3038cce000ff32003b332c0c83323ccb00e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 15566667217
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd03f70fdcff4c010304cf000c0c30f3c30c1
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03f333bcce000c00ec038f320ccb332fcc8c0e
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 15630667217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce000c00eccc8f32fccb00e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 15758667217
noncomputable def c1991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf03004f30fcc0cf0f0c033000c303030c3330
noncomputable def c1991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3040fd03070c133070fd
noncomputable def c1991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1991tll c1991tlr
noncomputable def c1991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830efcc800e0ccb3323ccb00e
noncomputable def c1991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0c3c30f03fc00c303333bcce000f303
noncomputable def c1991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1991trl c1991trr
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991tll_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tll.values = true := by
  decide +kernel
theorem c1991tlr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tlr.values = true := by
  decide +kernel
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1991tll c1991tlr (by decide +kernel) c1991tll_closed c1991tlr_closed
theorem c1991trl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991trl.values = true := by
  decide +kernel
theorem c1991trr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991trr.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1991trl c1991trr (by decide +kernel) c1991trl_closed c1991trr_closed
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 15822667217
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004cf000c0c30f0c3cf0
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdc3040fdc3f7cfd
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1992tll c1992tlr
noncomputable def c1992trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1992trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc003c00cccec038c0ef03bcce
noncomputable def c1992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1992trl c1992trr
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992trl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trl.values = true := by
  decide +kernel
theorem c1992trr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992trr.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1992trl c1992trr (by decide +kernel) c1992trl_closed c1992trr_closed
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 15886667217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff7cfdc3f4cfd0ff70c130040c133c003030c3c30f3c00fd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc003c00ccce303bc0ef33800e3ccbf320ccb03230cbc32cccb00e
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 15950667217
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32fff73fd3ff4332c307c010307cf000c0cf030043fd
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03f000cccef338c0e003b00ef03b003
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 16078667217
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff4c010304cf000c0c30f3c30c1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f333bcce00cc00ec038f320ccb332fcc8c0e
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 16142667217
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00cc00eccc8f32fccb00e
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 16206667217
noncomputable def c1997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff4c010304cf000c3c30f3c30c1
noncomputable def c1997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f333bcce00cc00ec038f320ccb332fccbc0e
noncomputable def c1997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1997tl c1997tr
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997tl_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tl.values = true := by
  decide +kernel
theorem c1997tr_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997tr.values = true := by
  decide +kernel
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1997tl c1997tr (by decide +kernel) c1997tl_closed c1997tr_closed
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 16270667217
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0cc83fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc03330cfc33c038cce3ccbf32003bcce
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 16398667217
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30040c1cfc0ff0ffc0cf0f3c00f000c3c30c3c03f0
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7cfd0ff73fdff04c3d0f073c13f04cfd
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc38cce0c3b30e3c3800ec038f320ccb332fccbc0e
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3f3cfcf03fc0cc0f33f3bfce00cf0f3
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 16462667217
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30040c100c0cf0f3c30c1
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00cc00eccc8f32fccb00e
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 16590667217
noncomputable def c2001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f4c0103070c1f3c0ff000c3c3033c3ff0
noncomputable def c2001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b3323ccbf32fff7c320ff73fd3ff4332
noncomputable def c2001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2001tll c2001tlr
noncomputable def c2001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03303cf0f33f3bfcef038ccef338033
noncomputable def c2001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffffcf03f0fcf3f33fcf0ff
noncomputable def c2001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2001trl c2001trr
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2001t⟩
theorem c2001tll_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tll.values = true := by
  decide +kernel
theorem c2001tlr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tlr.values = true := by
  decide +kernel
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2001tll c2001tlr (by decide +kernel) c2001tll_closed c2001tlr_closed
theorem c2001trl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001trl.values = true := by
  decide +kernel
theorem c2001trr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001trr.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2001trl c2001trr (by decide +kernel) c2001trl_closed c2001trr_closed
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 16718667217
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf3c00c100c3c3033c30c1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033ccbf3230c8332cccbc0e
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 16782667217
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f40fdc3f7cfd0307cf00007c3000c0c3033c30c1
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f3338c0ef03bcce3cc8332cccb032fff403230cbf32
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
