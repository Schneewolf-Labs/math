import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1859M : Machine 4 := unpackMachine4 150679477
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa3e909b1f30003426c7cc33e909b1f30cfa326c7cca3e839b1f30003326c7cca3e8c9b1f300030e6c7cc33e8000df328fa00037cca2f00001e500000000180c3cc0000600cbc0000794000c000de50cfa0e6c7cc
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d1f09b2745f47b26c9d1019f09b27468fa00085bd000c00216f4cfa00085bd019ec9b2744000426c9995e1e000e664000326c999a2ec0000a04cfa32707cca3e8c9c1f30cbb00002810000000ca040003270999
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 858195916) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d1f364e8c9f478073a32019f364e8ca8fa4d9382e000d364e0b8cfa4d9382e019e01ce8c8067800040e0001364cc080004e133025e1e0000c09f47b2709d1019639b2785f458e6c9e100000194c09f47800040e
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f458000b237d1600171680658000b237d1f364e90a8fa4e1363e019f364e9080658005c5a000d384d8f8cfa4d9363ea3e9364d8fa8bc007363e7d1f384e8c8cbc007363e000d364d8f8cfa4e1363e
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27864939058) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27835959761) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e139b2601cd938426c64d839b00018000), (unpackWindows 11 3 5 0x145e0cbc51f433e8bc3df4780cf7d16032c0030000), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 858195916) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27864939058) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27835959761) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 278679477
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03303b3c23f08003c0f70f100f70fc00c00fc03c43c2
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 790679477
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf40f100c00fcf0c403d
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfcce0f08c0e3338c33
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 918679477
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0e30cc03d00c00fc03c43c2
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 86719477
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20cf733d300b0c2
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cfce030f0c333383ce3c380cec33b3ce
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 150719477
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30f08c0e03c403003f003d
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 214719477
noncomputable def c1865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33f000f333000c3030c3c303c
noncomputable def c1865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3c4cf13fc73313cc4c3100c70310cc40f1
noncomputable def c1865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1865tll c1865tlr
noncomputable def c1865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecf08fc2003b0c23308f02ccf4c0203083c2
noncomputable def c1865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330f3ce3f380c3c338ccecc38f0e03383ce
noncomputable def c1865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1865trl c1865trr
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1865t⟩
theorem c1865tll_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tll.values = true := by
  decide +kernel
theorem c1865tlr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tlr.values = true := by
  decide +kernel
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1865tll c1865tlr (by decide +kernel) c1865tll_closed c1865tlr_closed
theorem c1865trl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trl.values = true := by
  decide +kernel
theorem c1865trr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865trr.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1865trl c1865trr (by decide +kernel) c1865trl_closed c1865trr_closed
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 406719477
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f08c0e3c380f100c033003f003d
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 470719477
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20cf733d300b0c2
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cfce030f0c333383ce3c380cec33b3ce
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 534719477
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccce3f38c0e0c083c23c3803d03c43f103f003003c03f00ff033d
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 598719477
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e000c30300f43c200c00fc03c4c0e
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 854719477
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403003f003d
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 1046719477
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f33c383c23038cce00f40f10fc40fc00c03f00ff033d
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 1110719477
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03ccf0e0f08c0e33383f100f43fc00c00fc03c433d
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 1174719477
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403003f003d
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 1238719477
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce3038f0e3f3803d0cf43fc00c00fc03c43c2
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1308967477
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303800f03c403003f03c2
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 2972967477
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdc78e779e9019800032840664d54ca10000aa44a0406e4d547e40000000ca04dc78003999e3f53bceea00004d54898e3f401ceea00030003794000000006038f30000180000caa45e5006e00007e4
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35e6aa73000caa218fc0030e6aa73371f79ab548067cd54446371e39ab548003000863f01b801cd4f80030019e32000caa678c80005225302371e0000c080000065302019e000103806e4ef353e
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 947005127145) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f3b8e779aa93bcc039aa91bcd439a80018000), (unpackWindows 4 3 5 0x1b86e3c0030000), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 947005127145) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 3036967477
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1980002e840678e358e1369e000e264000000328100011548a040004552899000d1549f10cfc0071aa833f11ac6aa00030003794000000006034f30000180000d1549e5006d00007dc
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3000863f000c38aa5ac067d62ac4a000d1ac54f80678e2ac4a000158aa46c067800040e000c005f4c80002a45302369e0000c0800000653020000a944c0806d007153e
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27873466593) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56351c6b154a3588071ac5438a80018000), (unpackWindows 5 3 5 0xda369e033c0030000), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27873466593) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 3676967477
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f0ccfcc03f0c0fc033f00f3cc3cf0003c000c0c030c00f000fc
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10c0080cf1c33c4ccf1003c700f1c00c40f31c3cc430f1
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0383f0e30f0833c20c038ccc200f080cc2c0308c0c2c330b03c2
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0f3303f000f3003c0c0fc3ccccf3300f3b03ce03ccc000f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 3804967477
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653023622000e6640670000ba936220000c0806c00008dc000000006031130000180000c000e2500000003281
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e6cae30000cad520c0004d95a9b000c0029d1c0005529483000c005f0e806c0073646000094a520c00056a9483
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28051506446) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x32b59b2a01cc73656a9aa5294a40018000), (unpackWindows 4 3 5 0x1b06c440030000), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28051506446) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 3868967477
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c0e03c403003f0002
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 5532967477
noncomputable def c1881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303800303c403003f03c2
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1881t⟩
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  decide +kernel
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 5596967477
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1003c430f1000c400fc033f00c31000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c0c000f0000c03ce03f380c030f03803c20c0383f020c0083c02003083f0e
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 5916967477
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c033303ccc0fce0033803ce000cc03c20cfc43ff1003c40030003f030310c3c4300e
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 6172967477
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f3003c0333338fce03cc3c203c43f103f003003c03f00ff0c0e
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 6236967477
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303803303c403003f03c2
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 7708967477
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303800f03c403003f03c2
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 9052967477
noncomputable def c1887tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303c03c30f000c3030ccc03f0
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc40f1c3c4cf100c7031c3f03fccff0c31
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1887tll c1887tlr
noncomputable def c1887trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e033b3c23f08c0ec308cc23008f0203083c2
noncomputable def c1887trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cf03003f00f3f3830333383cecf3b303
noncomputable def c1887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1887trl c1887trr
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1887t⟩
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tll.values = true := by
  decide +kernel
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tlr.values = true := by
  decide +kernel
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887trl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trl.values = true := by
  decide +kernel
theorem c1887trr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trr.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1887trl c1887trr (by decide +kernel) c1887trl_closed c1887trr_closed
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 9116967477
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf10fc73f130c40f1cff0031c0c70f1
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec338fc23038f0e33083c23c080c2c30b3c2
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f3030f3b3ce3f38f03
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 9180967477
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1c0c4c310ff33fc00c40f1
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338c0e3c380ce0f0b3c2030b0c23308fc2
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f3030f3b3ce3f38f03
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 9244967477
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fc0cf333c03f33f000f333000c3030c3c303c
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c233c4ff1300b33103c4c3100c70310cc70f1
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38fcec338cce0f38c0e3c3b3c233083c23f080ce
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc03c30fcc3c3c3cf0c0c3cc0cf03c30c00f
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 9372967477
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430f1033f00c3c003f0003133fc0cf3030fc00c30000c0c030330c0003c
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f03f383f0e00f380f030c03800c200f083c020ffc430020fc083c0e
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 9436967477
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430f1000c400fc033f00c31000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f03f383f0e00f380f030c03800c200f083c020ffc430020fc083c0e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 9500967477
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fcc0f033cccf30f0cfc033000c3030ccc003c
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f023fc4002c0080f1c3c7031cff003130c4cf1
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338cce3038f0e0338fc200383c2c308cc2cf0b00e
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f3c0c00fc03cc030c0c003cf38fcec00f303
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 9564967477
noncomputable def c1894tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1894tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf020308cf13fc4c0230c40f1cff0031c0c70f1
noncomputable def c1894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1894tll c1894tlr
noncomputable def c1894trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce3f08c0e33083c2cf08f0e
noncomputable def c1894trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0c0f303000f003300cf03
noncomputable def c1894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1894trl c1894trr
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1894t⟩
theorem c1894tll_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tll.values = true := by
  decide +kernel
theorem c1894tlr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tlr.values = true := by
  decide +kernel
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1894tll c1894tlr (by decide +kernel) c1894tll_closed c1894tlr_closed
theorem c1894trl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trl.values = true := by
  decide +kernel
theorem c1894trr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trr.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1894trl c1894trr (by decide +kernel) c1894trl_closed c1894trr_closed
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 9756967477
noncomputable def c1895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff130c40f1cff0031c0c70f1
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1895tll c1895tlr
noncomputable def c1895trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec338fc23038f0e33083c23c080c2c30b3c2
noncomputable def c1895trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0ccf3330f3b3ce3f38f33
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1895t⟩
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tll.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlr.values = true := by
  decide +kernel
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trl.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trr.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 9820967477
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d70005e33015c3a778cc0271353a33009c014e8cc000d353a33015c00178ccc47ca74eea311f0000ba8347ca74eea00034f5c894000000006000030003894347c0002ea0003014e8cc
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x194c080006b8530201a2e9de7e406880179f94e22005e7e5388ba779f9002b353a78400a814e9e1026a053a7840004f5c281347ca74efa000000032810000053a66409acd4e9e1
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330427427020) c1896tll c1896tlr
noncomputable def c1896trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2713bcd91800029d3d5602700bcd919388ba6af3a000c0bcd9180034ef36464e22002bce809acef3c3201a2002bce809a82f3c3201a2000143800a82f3c32002b3bcf0c8068ba6af3a
noncomputable def c1896trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x135c3a6a747001379b2b8d35c000a747000c0029d1c15c000a7470570e9a9d1c0003a7a483000179b2a6c004a9d3c6aae22000157ab88a9d355e01a2e9ebdc80003a7ae27
noncomputable def c1896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1251818838) c1896trl c1896trr
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43856642) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4f5c74f4e9dc00bcef305e6a74e6a7014e74d400280018000), (unpackWindows 10 3 5 0x135c02b8027004d400aa71101a200240030000), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330427427020) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896trl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896trl.values = true := by
  decide +kernel
theorem c1896trr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896trr.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1251818838) c1896trl c1896trr (by decide +kernel) c1896trl_closed c1896trr_closed
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43856642) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 10012967477
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff0000f00cf0333c0c3f030cc0cf30000c0c030330c0c0f0
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc400f10c3c43cf103ff00031003f00cfc00ff00c31
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e0fc380fc20c0383c0e0fc0800c20c0083c020cc0803c2
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c000f0303c030f03f383fce0f33803ce0cf380f33
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 10076967477
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c40cf1000c400fc033f000f1000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f03f383f0e00f380f330c03800c200f083c020ffc430020fc083c0e
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 10140967477
noncomputable def c1899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1c0c4c310ff33fc00c40f1
noncomputable def c1899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1899tll c1899tlr
noncomputable def c1899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338c0e3c380ce0f0b3c2030b0c23308fc2
noncomputable def c1899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30f0ccf3330f3b3ce3f38f33
noncomputable def c1899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1899trl c1899trr
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1899t⟩
theorem c1899tll_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tll.values = true := by
  decide +kernel
theorem c1899tlr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tlr.values = true := by
  decide +kernel
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1899tll c1899tlr (by decide +kernel) c1899tll_closed c1899tlr_closed
theorem c1899trl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trl.values = true := by
  decide +kernel
theorem c1899trr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899trr.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1899trl c1899trr (by decide +kernel) c1899trl_closed c1899trr_closed
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 10204967477
noncomputable def c1900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0031c3f333c03f03fcc0f33f000f333000c3030c3c033c
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c23308f023fc4c0203080f1c3c733130c43313cc4cf1
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1900tll c1900tlr
noncomputable def c1900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333cccfce0f3b3ce0ccc0cec338c0ecf08fc23c38cce
noncomputable def c1900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33cff3003c3f3c3cccf3cfcf00f
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1900t⟩
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tll.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tlr.values = true := by
  decide +kernel
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trl.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900trr.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 10268967477
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c0e03c403003f0002
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 11932967477
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303800303c403003f03c2
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 11996967477
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1003c430f1000c400fc033f00c31000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f0000c03ce03f380f030f03803c20c0383f020c0083c02003083f0e
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 12572967477
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38f0e33380330f080f10fc40fc00c00f00ff0c0e
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 12636967477
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303803303c403003f03c2
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 14108999477
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230380f100c0c3003f00cd
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 14109015477
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e00fc0cd0f08c0e3cc00fc00c0c300cc00f1
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 14109031477
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc00fc0ff0cf000c0c3003c03f0
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00fc3c203343cd0c08c0e
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 14109055477
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f000fc3cfc3f3f00c0f0f0f0fc3c03030000c3c030fc0c033f0
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd003f4f0fdfc3f400f13c3c4f3fcfc3f033fcfcff3f0f1
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc33833ce0c03bf00e3c338f002fc008fffd03ff43ffdffff403c2
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3ffc0fc333ffcf38003f3c0fcf33f
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 14109063477
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f130f7c3df3c00fc00c0c3033c3c31
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcce00fc33f0f08c0e0ff4ffdfff4cce
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 14109071477
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230380f100c0c3003f00fd
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 14109079477
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc0ef3f43c200fc0f103f7c3000c0c3003f0cfd
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 14109095477
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc0ff03f000c0c3033c0ff0
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00fcc0e03f43fd0f08cce
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 14109103477
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfce00fcc0e0ff43c233383f10ff00f13fc003030c0cf003f00fd
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 14109111477
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230380f100c0c3003f00fd
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 15644967477
noncomputable def c1916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c303c43c200c00fc30c4c0e
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1916t⟩
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  decide +kernel
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 15772967477
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fcc0e3c380ce3cc40f100c00fc30c43c2
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 15836967477
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10ccc43f31003c40c31003f00cfc0c0c43c31
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03800c200f08300e0f00833020cfc43ff10c0083f02
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f00c0c0f03000fc03ce0fc3800ce033380fce
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 16412967477
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10ff0c3100c00f003f0f31
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f3833300fccce3038f0e03383ce
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 16476967477
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33300fcc0e3c380ce3cc40f100c00fc30c43c2
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 16604967477
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf13fc43c230c4f3100c00fc0ff00f1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fcfce0338cce0f38333
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 17052967477
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c43cf1003f00cfc003c4cf3030fc00c30000c0c030330c0cff0
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f00f380fce03c0c300e0f0383f020c0083c0200f083f0e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 17116967477
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c43cf1030c400fc033f000f1000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0fce0fc3803ce03c0c03c20c0383f020c0083c02003083c0e
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 17692967477
noncomputable def c1924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffc30ff00ffc333f0c0fc033f003fc33cf0cff0300f00cf0000c0c03030fc000fc
noncomputable def c1924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c2cf30803c2cc30b3f020c3083cc2cc00b3ff10c00803f10c3c730f10ffc43f02
noncomputable def c1924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1924tll c1924tlr
noncomputable def c1924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ce30f3833cecf33b30ce0f33803cecfc3b300e0fc3b3fc203f083fc20c03830ce
noncomputable def c1924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfc0c3f330fcc33f000fc3f33cfccf3fce33f383fce03cccc03f
noncomputable def c1924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1924trl c1924trr
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1924t⟩
theorem c1924tll_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tll.values = true := by
  decide +kernel
theorem c1924tlr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tlr.values = true := by
  decide +kernel
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1924tll c1924tlr (by decide +kernel) c1924tll_closed c1924tlr_closed
theorem c1924trl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924trl.values = true := by
  decide +kernel
theorem c1924trr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924trr.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1924trl c1924trr (by decide +kernel) c1924trl_closed c1924trr_closed
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 17756967477
noncomputable def c1925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc400f10c3c40cf133fc000fc000c0c03030fc00cfc
noncomputable def c1925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f03f380f33000fc3f0e0fc0803c20c03803ce
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1925t⟩
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  decide +kernel
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 18332967477
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10c3c43cf1033f00c3c003f000f133fc0cf3030fc00c30000c0c030330c0003c
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f03c0c30030f00c3f0300f383c0e0fc3803c20f0083f020c0380fce
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 18972967477
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3038c3303c403003f03c2
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 20508967477
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccce3038f0e3f380f10fc40fc00c00f00ff03c2
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 21788967477
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303803f03c403003f03c2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 23452967477
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c43cf1033f00c3c003f000f133fc0cf3030fc00c30000c0c030330c0003c
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0fce0fc3803ce03c0c03c20c0383f020c0083c02003083c0e
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 23516967477
noncomputable def c1931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c43cf1030c400fc033f000f1000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0fce0fc3803ce03c0c03c20c0383f020c0083c02003083c0e
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1931t⟩
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  decide +kernel
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 24092967477
noncomputable def c1932tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00cf0333c0c3f030cc0cf30000c0c030330c0c0f0
noncomputable def c1932tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0cf3c003f0c0fc00cf0c33c300f00c3c330f00f3c
noncomputable def c1932tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c1932tlll c1932tllr
noncomputable def c1932tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc730f10f3c73cf133ff000f100ff0c3fc03ff030f1
noncomputable def c1932tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0b3c020cc0b33020c00b3002ccfc43ff1cffc43c02
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1932tlrl c1932tlrr
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c1932tll c1932tlr
noncomputable def c1932trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0803c20cf0b33c2033083cc20030830c2cc30b3cc2
noncomputable def c1932trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b330e0fc3b3f0e0f03b3c0ecff08300ecc038330e
noncomputable def c1932trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1932trll c1932trlr
noncomputable def c1932trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff380fce33f383fce30f3833ce0f33b3cce00f3b33ce
noncomputable def c1932trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc033f30cfc0f3f300fc0c3f0fccf3f33000fccc3f
noncomputable def c1932trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1932trrl c1932trrr
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1932t⟩
theorem c1932tlll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlll.values = true := by
  decide +kernel
theorem c1932tllr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tllr.values = true := by
  decide +kernel
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c1932tlll c1932tllr (by decide +kernel) c1932tlll_closed c1932tllr_closed
theorem c1932tlrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrl.values = true := by
  decide +kernel
theorem c1932tlrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrr.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1932tlrl c1932tlrr (by decide +kernel) c1932tlrl_closed c1932tlrr_closed
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trll.values = true := by
  decide +kernel
theorem c1932trlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trlr.values = true := by
  decide +kernel
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1932trll c1932trlr (by decide +kernel) c1932trll_closed c1932trlr_closed
theorem c1932trrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrl.values = true := by
  decide +kernel
theorem c1932trrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrr.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1932trrl c1932trrr (by decide +kernel) c1932trrl_closed c1932trrr_closed
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 24156967477
noncomputable def c1933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c43cf1003c400fc033f030f1000f0c3f033fc0cc30000c0c03033cc00c3c
noncomputable def c1933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0fce0fc3803ce03ccc03c20c0383f020c0083c02003083c0e
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1933t⟩
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  decide +kernel
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 24732967477
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e030c0f100c033003f03c2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 25052967477
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13ce3f7900048e6cde40012ccbf790004e78fde4002a002b6f13ba800adbc00000000602bbb0000180000c000e2513bb00038cc
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9dcd99e3e05760002cab75d8000b2a027601cecc8068800050e0576000e76775d80039d900000194c0b768800050e
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19e3f29c00071f94830000053ea6c000332fca74eea01cd9b80004d9948302779e738f809df39ce3e002a01cd9b800065f9483
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f39c7ef00133665fbc004b33c7ef00139e71fbc09d8e6ccd7000c0029f1d3bb000a7c7000039b335c09d814fadb
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 121175207) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42332311102) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe7399e7199e4d9900e7ce3f3c7b32f1cd800280018000), (unpackWindows 9 3 5 0x6ebb057604ed3bb2775002a00240030000), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 121175207) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42332311102) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 25372967477
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3f38f0e33380f30f080f10fc40fc00c03f00ff0c0e
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 25436967477
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcfce3c38cce03cc3f10f083fc00c00fc03c4c0e
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 2595399477
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4ccdc3c403103c4cf133f00fcc3f3c3000c303000f3cfc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb00fcffbc3e0ff8ffeff0b3c23f0b0c230080c20f08c3e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 15395399477
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4ccdc3c4c3103c4cf133f00fcc3f3c3000c303030f3cfc
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb03fcffb0fe0ff8ffef0fbfc230fb3c2f0083c23f080fe
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 1315439477
noncomputable def c1940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f03f0cfc00f000c3030f0c30f0
noncomputable def c1940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ffc33f3cfc0ff3ffc
noncomputable def c1940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1940tll c1940tlr
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffef3f83fefffbc3e0f08c3ef334ff1ffc4ccdf008cfe
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1940t⟩
theorem c1940tll_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tll.values = true := by
  decide +kernel
theorem c1940tlr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tlr.values = true := by
  decide +kernel
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1940tll c1940tlr (by decide +kernel) c1940tll_closed c1940tlr_closed
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 2595439477
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c230f80f100c3c3003f0ccd
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 3875439477
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023337ccd33c40f1c3c7cf133f00fcc3f3c3000c303000f3cfc
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ffffb3fe3ff830ff0fbfc230fb3c2c3083c23f083fe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 7715439477
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f00cfc3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3c3e0ccf83f3e0ff3403c20c3343ccd0cf34303e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 10275439477
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc003c4f3f03ffc000fc03cc0f0f0000c0f03000cc0fcf0
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c333e0fcf8030f0300803c20c33433cd0ff34303e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 15395439477
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c4cfc00c3c3003f3cfc
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe0f08c3ef0f8ffe
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 16675439477
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023337ccd33c40f1c3c7cf133f00fcc3f3c3000c3030c0f3cfc
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ffffb3fe3ff833ff0fbfc230fb3c2f3083c23f083fe
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
