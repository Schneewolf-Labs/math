import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1863M : Machine 4 := unpackMachine4 14668773217
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ceeb4005d6109c00000000ca040004ee32810016001e7000059e109c0000000006000001e77180000109dc600005c2109c0
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10c44210ac243100001c790c400f0ac243107842b080029e7740e01500000e098870000382000a0001038002c27740e
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69286829) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4210597015003cd978054421365e000003c165ca86421044e43110ac2b08a86000744e2a187841138a86561044e
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10c4000783b2a19585608c0541e1083301510ac20cca861e158232a1803c208c002c210823000b584208ca864215823
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119395) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152215222978) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x213b9e77ac2b0854f0ac21301e70ac2b0842103c2003c00038000), (unpackWindows 5 3 5 0x150c431002a00028000), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69286829) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119395) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152215222978) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 14668789217
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0cb332c3c80f100c0cf03fc03fd
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c3033038f0e000ccc3
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 14668797217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb032ccc80f100c0cf03fc03fd
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c33f0c3033038f0e000ccc3
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 15948645217
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f330fcc30cff0323038cf100c00f1f3c7c0e
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 21068645217
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30cb0032300c800f1000c000f0033c003f1
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcb0cf2c0fc8cf32c0cc8c332c3ccb00f2
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c30ce0f338c30e0c038cc0e0f038cf0e
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccfc3030fc3cc33030c30c33330cc3c3
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 22348645217
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30cfcc0e3c38cc3cccb0f200c00f1c0cb3f2
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 22476645257
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100c83f1cfc4ff1c0c40f100c0c0cf0330f1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0f333cfcf3333bcce30cb00e30380f3
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 716781297
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff103f43f1cfc4ff1f0300f100c0c3030330f1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f33038cce00cb032c03bcce
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 716645337
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf032303bc0c00c000c30300f1
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 716709357
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c0c800e303800d3037c0c00c0c0c03c4032
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 716789357
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d00c8c3d03c403d0cf7f0c3333c0c00c0c0c3c33ccc
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc0f33c380ce33cc00e30380f20ccb332c3c830e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 716709437
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33703233f3cfc00c3c30f0f00f1
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcff0e303830e3c38cf3
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 716789437
noncomputable def c1875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320038cfdf3f4032f0f00f100c3c3030f30f1
noncomputable def c1875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cf38fce033b0ce0f3bfce
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1875t⟩
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tl.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875tr.values = true := by
  decide +kernel
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 8396645457
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4f3c00c3c3c0cf3f3c
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc0ec0cbc323038cf3
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 23756645457
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe3038032c0cbc32f0c40f100c0c3cf0f30f1
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0f333cfcf33f3bfcec3383cecf380f3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 21196645477
noncomputable def c1878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbffc03c70f10ff33fc00c0c3cf0f0ffc
noncomputable def c1878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fccf3f3cccfff3380f3c038c0e333b0f3
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1878t⟩
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tl.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878tr.values = true := by
  decide +kernel
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 716693497
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3303bccdc0cbc3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 716781497
noncomputable def c1880tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3c00c3c3030f00f1
noncomputable def c1880tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdffc4cfdf3f73fd
noncomputable def c1880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1880tll c1880tlr
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cfc333f3bfce03cc3ce333bcce033800ec038c0ec33b3ce
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1880t⟩
theorem c1880tll_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tll.values = true := by
  decide +kernel
theorem c1880tlr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tlr.values = true := by
  decide +kernel
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1880tll c1880tlr (by decide +kernel) c1880tll_closed c1880tlr_closed
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 716789497
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320038cfdf3f4032f0f00f100c3c3030f30f1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3303cf0f3cf38fce033b0ce0f3bfce
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 716645537
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a1407de2a268501f78a82cd007de2a113401f78a89cd007de2a10aa800079c52aa0001e7000001f7694000000006000003eed180016a0001e7005401f78a8
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x44e6fbc6686739bef19a12a26fbc6686689bef19a12ce6fbc66840005da3281000afbc66850a5000fbd42a14003ef52685000fbd40000000ca04059bef19a1
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671153108) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x429400014f805981f7446000afbb503805401f75369a1400014f90a5000038252940000e0a7343ef19a92cd0fbc66a51343ef19a901500000e08002800040e
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a14001eaad0a50007aab2a14003d5780028007aa32a14001eaacb34000f55e44d0003d57913981f74469a2607dd118b3981f74469ce607dd11a734000f55e
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724106703942) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22614579625) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ee003df768000), (unpackWindows 15 3 5 0x139cd13996739a26544c059a14a9a14542a73422682cd002a00028000), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671153108) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724106703942) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22614579625) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 716709557
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0337ffc03c4ccdf3f3f3c33f3c3c00c0c3c3cf0ffc
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc0f30c38f0e33cc3f2cfc80f20ccb332c3c8c0e
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 716789557
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c40fd33f4cfc00c0c3cf0f0ffc
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333ccc0ec0c83f200380ce
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 8396645597
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c0cbf3cf3f3ffcf0f033c00c033030f0f3c
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3033cccf3c380f3c3cb3f23038cf3
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 21196645597
noncomputable def c1886tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe5d409eebc15c7027baf0015409eebc0b75027baf0bdd409eebc15cc800099c77320002670000027b894000000006000006dbb18001720002670004827b6c4
noncomputable def c1886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x571c0000e09dc700003822ab93dd6ee6eae4f75bb901540000e0af7bcf75ba9e5ef3dd6ea405bcf75ba90000dd8ca04002cf75ba92def3dd6ea55cbcf75ba9
noncomputable def c1886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1886tll c1886tlr
noncomputable def c1886trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd4004f9baf750013e6ee5ee09ed5595cb827b55601553db79b805b827b5562dee09ed55aeae000074e000bb6ed438aae027b736e3b80001d3af7b827b556
noncomputable def c1886trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eae0013de7e3b8004f79f8ee0007cbb000a004f79caae0013de7000a001f2acaae0007cbb571c004f9b80004f7148300013db769eeae0007cbb
noncomputable def c1886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948417203822) c1886trl c1886trr
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27bdb76004e7b68000), (unpackWindows 15 3 5 0x1c772eae155c572fcbdef7b96f7016eae3b9755eea2dd402a80028000), c1886t⟩
theorem c1886tll_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tll.values = true := by
  decide +kernel
theorem c1886tlr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tlr.values = true := by
  decide +kernel
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1886tll c1886tlr (by decide +kernel) c1886tll_closed c1886tlr_closed
theorem c1886trl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trl.values = true := by
  decide +kernel
theorem c1886trr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886trr.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948417203822) c1886trl c1886trr (by decide +kernel) c1886trl_closed c1886trr_closed
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 8460661217
noncomputable def c1887tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c4f3000c0330ccc3f30
noncomputable def c1887tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0373f10037cf103c70f133c43f1
noncomputable def c1887tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1887tlll c1887tllr
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8fcd0f373cdff34ccd03370cd3c37c0d0c3730dfc37ccd
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1887tll c1887tlr
noncomputable def c1887trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f2ccc8f3203c8cf2
noncomputable def c1887trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f0efc3830ec038c0ef03b30e
noncomputable def c1887trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1887trll c1887trlr
noncomputable def c1887trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3fff3cfccff3033fcf3c3cccf33f38cce0f3b3ce03cc3f3
noncomputable def c1887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1887trl c1887trr
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1887t⟩
theorem c1887tlll_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tlll.values = true := by
  decide +kernel
theorem c1887tllr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tllr.values = true := by
  decide +kernel
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1887tlll c1887tllr (by decide +kernel) c1887tlll_closed c1887tllr_closed
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tlr.values = true := by
  decide +kernel
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887trll_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trll.values = true := by
  decide +kernel
theorem c1887trlr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trlr.values = true := by
  decide +kernel
theorem c1887trl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1887trll c1887trlr (by decide +kernel) c1887trll_closed c1887trlr_closed
theorem c1887trr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887trr.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1887trl c1887trr (by decide +kernel) c1887trl_closed c1887trr_closed
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 21260661217
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f13fc3ff000c03f0cfc0031
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd3037c0d3fc7ff100340cd
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3380cec338cce003b00e00cb03230c8c0e
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff33cfcf303fc0f3cf38fceff3b0f3
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 780693357
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf032303800d00c0c0c03c7c0d
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 780693377
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf3c0c800e3038c0df034c0c00c000c03c4032
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 780693577
noncomputable def c1891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cbf0df034f0d3334f3c03c4c3c00c003c0cf0c0d
noncomputable def c1891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc0f33c380ce33cc00e30380f20ccb332c3c830e
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  decide +kernel
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 8460701217
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c0d3c37f0d03c400d00c033000c4c0d
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c38cf33fcf0f230cb3323cc8c0e
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 21260701217
noncomputable def c1893tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002d5edaa0472557b6a811cbd5edaa0000b07b6a811c941edaa00000000060000055ed1800001a7b46011cbc1edaa0
noncomputable def c1893tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a38f6d5574a8e3db5bc99238f6d6f26e8e3db5bc90000086945405c800081d0000daa8a04000434a2810000f6d54551cc801083d
noncomputable def c1893tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64631425) c1893tlll c1893tllr
noncomputable def c1893tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe491086afc792436aabf1e5d0daaafc4054421abf192380843596e8e0210d65ba38f6d55740028010d652a38084359405436aabf1
noncomputable def c1893tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e8bbdb57aa000af6d5ea8a8bbdb57aa922ef6d5ea8002d5ed40e01500000e08002800040e000b07b5038002e9ed40e
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948218002417) c1893tlrl c1893tlrr
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2512083703133) c1893tll c1893tlr
noncomputable def c1893trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a3808424f8054434fe36e4910d3f8db974434fe360150dabf8db92436afe360151083f8db924420fe36e5d1083f8db97436afe36
noncomputable def c1893trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11c941ed4569238086a4fae8e021a93e47240041f0ae8e3db593eba3808424f8a8e3db593e9238f6d64f8a8e021a93e
noncomputable def c1893trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2512021162302) c1893trll c1893trlr
noncomputable def c1893trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10d3da5e48b82107eaba2e0841fa800036af697472fa7b51591c900107ea472557b51591cbd5ed4564725a7b5158a8b82107ea
noncomputable def c1893trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x397436af6dfe5d1083db7c05436af6dfe490dabdb7c054420f6df2a38083f32e48e020fccbba38083f32f924420f6df
noncomputable def c1893trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671120547) c1893trrl c1893trrr
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222926849110) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 673294250) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x869eda821000210d3db57c20fd3db57b60f68000), (unpackWindows 10 3 5 0x2e8e491c2a388e5d1c972e8e49002a00028000), c1893t⟩
theorem c1893tlll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlll.values = true := by
  decide +kernel
theorem c1893tllr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tllr.values = true := by
  decide +kernel
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64631425) c1893tlll c1893tllr (by decide +kernel) c1893tlll_closed c1893tllr_closed
theorem c1893tlrl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlrl.values = true := by
  decide +kernel
theorem c1893tlrr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlrr.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948218002417) c1893tlrl c1893tlrr (by decide +kernel) c1893tlrl_closed c1893tlrr_closed
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2512083703133) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trll.values = true := by
  decide +kernel
theorem c1893trlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trlr.values = true := by
  decide +kernel
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2512021162302) c1893trll c1893trlr (by decide +kernel) c1893trll_closed c1893trlr_closed
theorem c1893trrl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trrl.values = true := by
  decide +kernel
theorem c1893trrr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trrr.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671120547) c1893trrl c1893trrr (by decide +kernel) c1893trrl_closed c1893trrr_closed
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222926849110) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 673294250) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 14860717217
noncomputable def c1894tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff103c70f133c7cf03fc3c3000c0c3033c3ff0
noncomputable def c1894tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032cf34fcdff34ccdf3340cd3037c0dc3343cd
noncomputable def c1894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1894tll c1894tlr
noncomputable def c1894trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33cf3bfce0ccf0cef33bc0ec038c0e03383ce
noncomputable def c1894trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fccf303cf0f3f3ccc3f
noncomputable def c1894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1894trl c1894trr
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tll_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tll.values = true := by
  decide +kernel
theorem c1894tlr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tlr.values = true := by
  decide +kernel
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1894tll c1894tlr (by decide +kernel) c1894tll_closed c1894tlr_closed
theorem c1894trl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trl.values = true := by
  decide +kernel
theorem c1894trr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894trr.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1894trl c1894trr (by decide +kernel) c1894trl_closed c1894trr_closed
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 780773377
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4f3dfcf7cfd30f4fcc03c4ccc00c00cc0f33c3d
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc0f30c38f0e33cc3f2cfc80f20ccb332c3c8c0e
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 780773577
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f7c3d33f43fc00c00fc33f00f1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333ccc0ec0c83f200380ce
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 3468693217
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c3030c0c70f1
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033ccf330c8c0ef03bcf3
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 3468773217
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cbff1cfc4ff100f40f1c3c70f000c00f0c0c43f1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff3ccc0ff03c0f3c3ccccec038c0ef338cf3
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 8588645337
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc0e33cc0f100c000c3033032
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 8588645377
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30380f333cc032c0c8c0c00c000c03c400e
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 8588645397
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3003f03200c0c0c03c4c0e
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 8588645457
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcf3c3103c433c00c0c3cf0f0f3c
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc0ec0cbc323038cf3
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 8588645477
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbf32f0cb332c3c8f3c03c4c3c00c03300cf3032
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3ccf33fccc0e3fcbff23c3bc0f
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 8588645577
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f2003b332c0c833203c8f3c03c4c3c00c003c0cf0032
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f303fc0ffc3ccf30fcc0ce0c38f0e03ccff3
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 8588645597
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cff33c38cf3f03f0f2c0cb3323cf00300cc0c3c03c4c0e
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 14988781217
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cbffd00cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf330ff0f3ff380f333cf3cef3383cec33b00e30380ce3338fce
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 14988789217
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0338032c0c800ec3c4cfd00c3c3003c7cfd
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3fff380f30f3b3ce3f3b0f3
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 21388645337
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb032ccc8fcc00c030c33300f1
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff33038f0e33cfc3f
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 21388645377
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8c0ec3cb33203c83f2c0c8fcc03c4ccc00c00cc0f30332
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3fcff330fccf33c380f30fcfc3f
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 21388645397
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c403f133f30c3cc3cf30ffcc0f330f0cc03330c0cc000c00cf00c330fccc
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330cccc30ce30c38cf0e0f33b0ff23003b0cf2300cb00f2c0fc8300e
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f00cff303f33fccfff33c0fcfcf330fccf0f3303cc30f30f3ccf3f3
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ffffffff33ffcf3fffcfffcfffff3fcc3fc3f3f3ccfff33f3fcfff0ff
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 21388645537
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a14003ef52685000fbd42a1407de2a268501f78a8000a003ef50b3401f78a844d007de2a000001f7694000000006000003eed180015007de2a273401f78a8
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd0fbc66a51343ef19a944e6fbc6686739bef19a10150fbc66a4a89bef19a19a26fbc6684002bef19a10000000ca040005da32810166fbc6684b39bef19a1
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143803542484) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a2607dd118b3981f7446429400030f805981f74462a2607dd118002beed40e015007dd4d94ac000038201500000e090ac0000382000a000103a6850000c3e
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a14001eb8d0a50007ae352aa0001e7c0028007aa32a14001eb8ca85000f55e016a0001e7d134000f55e9ce607dd118b34000f55e9cd0003d5790aa800079f
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1183668204614) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694084237737) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ee003df768000), (unpackWindows 15 3 5 0x139cd13996739a26544c059a14a9a14542a73422682cd002a00028000), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143803542484) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1183668204614) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694084237737) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 21388645577
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe00cb0320fc83fc00c00fc33f00f1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ffc3f33fccf303383ce03cc3f3
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 21388645597
noncomputable def c1913tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15116b6b3116545adaccb2acd6b6b3156b35adaccb5acd6b6b3005435adacc4594d6b6b3000046af1800000000060000036af180000ad6b6b30a8b35adacc
noncomputable def c1913tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d6b0011acc0000000ca040028011acc45940046b3156b0011accb2ac08b6b3156b022dacc55ad16b6b32d6b45adacc2a2c08b6b32d6b022dacc
noncomputable def c1913tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069632502476) c1913tlll c1913tllr
noncomputable def c1913tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x459516b6cdacab45adb36b2acd6b6cd956b35adb36b5acd6b6cd8002b6af40e000b1abd03ad6b000038201500000e0acab0000382000a000103916535adb36
noncomputable def c1913tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x540235b3e45940002d1956b0011b36b5ac0046cd805435b5b3e55ac08b6cdad6b022db36b5ad16b6cd9165022db36b2ac08b6cdacab0011b36
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471904668470) c1913tlrl c1913tlrr
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1913tll c1913tlr
noncomputable def c1913trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6d668ca8b35b59abb2a6000227ed69800089f000a001e68c00035b5797000008d5e5ca8b45ad556b5ac0002d18a8b35ad5562a2c0045558059800089f
noncomputable def c1913trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1169c5ad6d755a716b5b5c059c5ad6d72a2716b5b5eca9c5ad6d745a6d6b5b5d569b5ad6d70166d6b5b5ca89b5ad6d7b2a6d6b5b5ed69b5ad6d7
noncomputable def c1913trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724509612459) c1913trll c1913trlr
noncomputable def c1913trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d6b00079db0150d6d676ed6980116d74594001e76d56b00079dbb5a608b5b5d16980116d72a2608b5b5eca9822d6d755a608b5b5d56980116d7
noncomputable def c1913trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x156b02359dbb5ac08d676d56b45b59dbb5ad16d676ecab02359db015116d676d16545b59dbb2acd6d676d56b35b59dbb5acd6d676ecab45b59db
noncomputable def c1913trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195399403995) c1913trrl c1913trrr
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120769455831) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471831608134) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2356b6a0046357b6af045b16b5ad68000), (unpackWindows 8 3 5 0xb5acab5acab1516459402a00028000), c1913t⟩
theorem c1913tlll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlll.values = true := by
  decide +kernel
theorem c1913tllr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tllr.values = true := by
  decide +kernel
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069632502476) c1913tlll c1913tllr (by decide +kernel) c1913tlll_closed c1913tllr_closed
theorem c1913tlrl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlrl.values = true := by
  decide +kernel
theorem c1913tlrr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlrr.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471904668470) c1913tlrl c1913tlrr (by decide +kernel) c1913tlrl_closed c1913tlrr_closed
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trll.values = true := by
  decide +kernel
theorem c1913trlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trlr.values = true := by
  decide +kernel
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724509612459) c1913trll c1913trlr (by decide +kernel) c1913trll_closed c1913trlr_closed
theorem c1913trrl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trrl.values = true := by
  decide +kernel
theorem c1913trrr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trrr.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195399403995) c1913trrl c1913trrr (by decide +kernel) c1913trrl_closed c1913trrr_closed
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120769455831) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471831608134) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 1036645237
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03230383cc00c000c03300f1
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 1036693257
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3303b0f2cfc8f0ec0c80cd0f343cc00c033003c7332
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 1036709257
noncomputable def c1916tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55d403e6bc005500f9af02dd403e6bc0aae00f9ac80000000060000069a9180000003e5c52eae00f9ac8
noncomputable def c1916tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e7cd6ea40003523281000a7cd6ea6f751e39af0015478e6bc0b751e39af055d478e6bc00000003281
noncomputable def c1916tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261223377648) c1916tlll c1916tllr
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdd47cd6fc4b751f35bf155d47cd6fc40070007d6555ef1cd6ea6f7bc735ba901547cd6fc6eabc735ba9016f1cd6ea4aabc735ba9bdee7cd6ea6eab9f35ba92dee7cd6ea557b9f35ba9000b1cd6ea4b7bc735ba9
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733264173993) c1916tll c1916tlr
noncomputable def c1916trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbdee03e5558b7b80f955655ee03e5558aab80f9556bab8001e51805b80f9556baae03e5558aae00fa936bab800024780551f4de26000ba6a543b929000038257240000e08002800050e5724000247800000fa6ba
noncomputable def c1916trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbab803c732eeae0007ccb2ab803c732d5c90007ccb00007d3520c0028007cab2ab8001f32ef7500f1e66bdd4001f998b7500f1e662dd4001f998b7b9e3955655ee78e555af7b9e3955655d4001f9995c900078ea
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24593536342) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1f478e407c80f13e9ba6a40038000), (unpackWindows 15 3 5 0x17570aae5ef755ee5bdeeab9557016eae4af752aea2dd402a80028000), c1916t⟩
theorem c1916tlll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlll.values = true := by
  decide +kernel
theorem c1916tllr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tllr.values = true := by
  decide +kernel
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261223377648) c1916tlll c1916tllr (by decide +kernel) c1916tlll_closed c1916tllr_closed
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlr.values = true := by
  decide +kernel
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733264173993) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trl.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trr.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24593536342) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 1036717257
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cb0cf2c00c80ccd03f34c03200fc403cc003c433f0000c00cf00ffc000cd
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f333fccc0f300ccc0f330c3cccf0e0c338300ec3fc8c00e30c383cce
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 1036749257
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c8c0e03c40300f300fd
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 1036789257
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd48ca06f7500f9af0e5d403e6bc00000003281572403e6b0005500f9af0000000006000006da9180000003e5c50b7500f9af0
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94240000e0aeae1f35bc9001c001f7940550000382e5ee7cd6ea55cb9f35ba9016e7cd6ea4b7b9f35ba9bdee7cd6ea4aae1f35bc9
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdee03e555800000fb6ba016e03e5558b7b80f9556bab800024780551f6de26000a0001438002eda950ee4a00002478aae00fb936
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbab8001f32c0028007cabe4a0001f32caae0007ccbe5d4001f9995c9000786e572e03e5558b750007e66bdd4001f9980001f6d483
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3950162974038) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497064539010) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f93edbb6a40038000), (unpackWindows 15 3 5 0x17570aae2b97e5ef7bdcb7b80b75725c9439755eea2dd402a80028000), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3950162974038) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497064539010) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 1036797257
noncomputable def c1920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001958ca04b5400f79e8455003de7a2b5400f79e82a3403de6e2a8d00f79b8000000006000001f2b180000003dd85005400f79e8
noncomputable def c1920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11541ef3ae9ad507bceba40060007cdd01507bceba4b541ef3ae92d6a7bcea8515a9ef3aa1016a7bcea84a8a9ef3aa1aa2a7bcea86b5a9ef3aa1
noncomputable def c1920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543969) c1920tll c1920tlr
noncomputable def c1920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8a80f744e2d6a03dd13805400f9d2e016a03dd138a8a80f744e000a7cad0391a7000081ed3a00000e091a80000382000a000103aa8d000081e
noncomputable def c1920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa34001ef0c00000f95b3469c001ef0ca8d0007bc3ad50001f578a8d0007766ad6a03dd138b540007d5e4550001f5780028007ba3
noncomputable def c1920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192525526094) c1920trl c1920trr
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf901ee7cac0038000), (unpackWindows 15 3 5 0x15468a8d56b5456a5ad6a8a9515016a8d3ab5422a82d5002a00028000), c1920t⟩
theorem c1920tll_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tll.values = true := by
  decide +kernel
theorem c1920tlr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tlr.values = true := by
  decide +kernel
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543969) c1920tll c1920tlr (by decide +kernel) c1920tll_closed c1920tlr_closed
theorem c1920trl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920trl.values = true := by
  decide +kernel
theorem c1920trr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920trr.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192525526094) c1920trl c1920trr (by decide +kernel) c1920trl_closed c1920trr_closed
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 1036645277
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c3f0000c003f0c0fc3c3f0
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033800cec033b000e000c8c03200038300e
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf00f30c3cff3ce0cf3b33ce3cf3800f3
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 4876645297
noncomputable def c1922tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c3f0000c003f0c0fc3c3f0
noncomputable def c1922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c1922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1922tll c1922tlr
noncomputable def c1922trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c0cef033b000e000c8c03200038300e
noncomputable def c1922trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033f30f30033f00f33cf3bf3ce003cc30f3
noncomputable def c1922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1922trl c1922trr
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1922t⟩
theorem c1922tll_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tll.values = true := by
  decide +kernel
theorem c1922tlr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tlr.values = true := by
  decide +kernel
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1922tll c1922tlr (by decide +kernel) c1922tll_closed c1922tlr_closed
theorem c1922trl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trl.values = true := by
  decide +kernel
theorem c1922trr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trr.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1922trl c1922trr (by decide +kernel) c1922trl_closed c1922trr_closed
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 8716645297
noncomputable def c1923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc0e3c38ff3c3cb032ccc83cc00c033003c73f2
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1923t⟩
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  decide +kernel
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 9996645297
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cff23038cf303c703200c03cc0cc4cf2
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
