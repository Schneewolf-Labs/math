import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1925M : Machine 4 := unpackMachine4 11276645297
noncomputable def c1925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x555403de78005500f79e02d5403de780aac00f79c00000000060000069a9180000003ddc52aac00f79c0
noncomputable def c1925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a7bceaa40003523281000a7bceaa6b551fb79e001547ede780b551fb79e055547ede7800000003281
noncomputable def c1925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977755527648) c1925tlll c1925tllr
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e095551ef3ae1ad547bceb840551ef3ae1556bdbceaa6b5af6f3aa92d547bceb86aaaf6f3aa9016bdbceaa4aaaf6f3aa9ad6a7bceaa6aaa9ef3aa92d6a7bceaa555a9ef3aa9000bdbceaa4b5af6f3aa9
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732995467945) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d6a7edd53ab5a80f754e016a7edd538b5a80f754e2aaa03dd53aaaa80f754e556a03dd53800000fa6ba01547d37098aac00fa836562000020795880000382000a0001438002e9a950eaab0000207805a80f754e
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c001f57caac00fdbc3aab003f6f0caac0007bc3000a001eead5880007bc3aab0001ef0eaac0007876ad5403f71795880007eeaad54001f17ab5a9fb754e2d54001f1795550007c5e2d5403f71780001f4d483
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1467435677006) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3369401844610) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1fa03e8fdb80f73e9ba6a40038000), (unpackWindows 15 3 5 0x15560aac56b5556a5ad6aaa9555016aac42b552aaa2d5402a80028000), c1925t⟩
theorem c1925tlll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlll.values = true := by
  decide +kernel
theorem c1925tllr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tllr.values = true := by
  decide +kernel
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977755527648) c1925tlll c1925tllr (by decide +kernel) c1925tlll_closed c1925tllr_closed
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732995467945) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1467435677006) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3369401844610) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 17676645297
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff3038cf303c40300f33032
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 18956645297
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c73cc03c4ccc00c00ccc3303cc
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03f30fccf33038c33f0cc03f
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 21516645297
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3003ccc0f30c3f0000c003f0c0fc3c3f0
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff1003c700f103fc4cff1
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c0cef033b000efffc40032300c8300e
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff30f3003ff00f33cf3bf3ce003cc30f3
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 24076645297
noncomputable def c1929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd48ca0715500f79e0562003de7c00000003281015403de780b5500f79e0000000006000006da9180000003ddc52b5500f79e0
noncomputable def c1929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x87200000e0aaac1ef3ac101540000e095880000382c56a7bceaa558a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa4aac1ef3ac1
noncomputable def c1929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1929tll c1929tlr
noncomputable def c1929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc56a03dd53805a80f754e2d6a03dd53ab5a80f754e01547db7098aac00fb836000bb6a543aaac000081ec438000207800000fb6ba
noncomputable def c1929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c001f77caac0007bc3aab0001ef0f10e0007bc35620001f9b80001f6d4832d54001f17ab550007c5ec554001f1780028007bab
noncomputable def c1929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288335182) c1929trl c1929trr
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f73edbb6a40038000), (unpackWindows 15 3 5 0x18872aac1558562b8ad6b5a96b5016aac4315556aa2d5402a80028000), c1929t⟩
theorem c1929tll_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tll.values = true := by
  decide +kernel
theorem c1929tlr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tlr.values = true := by
  decide +kernel
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1929tll c1929tlr (by decide +kernel) c1929tll_closed c1929tlr_closed
theorem c1929trl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929trl.values = true := by
  decide +kernel
theorem c1929trr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929trr.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288335182) c1929trl c1929trr (by decide +kernel) c1929trl_closed c1929trr_closed
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 25356645297
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001958ca0673400f58d82a2c03d63a268b00f58e8015003d6360b3400f58d8000000006000001f2b180000003d585113400f58d8
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27341eb19d901500000e080541eb19d92cd07ac67651341eb19d92ce67ac66851399eb19a101667ac6684a899eb19a19a267ac66867399eb19a1
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703273377) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3980f544644e603d511805980f54462a2603d511a68980f54469a2c0001c7916d000071eb69c0000e08002800040e000a7cad03805400f9b2e
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18001f35ca8b0007abb9a2c001eaed16d0007abb2a2c001f5980028007aa32cd0001ed591340007b569cd0001ed5800000f95b3
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495636038) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195879957378) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf901ea7cac0038000), (unpackWindows 15 3 5 0x8b6a68b15169ce689ccb39cd132a2602ce73422682cd002a00028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703273377) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495636038) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195879957378) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 1036645337
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cfc8c0e3c3b032ccc83cc00c033003c70f2
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 2316645357
noncomputable def c1932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3ccf23fc8c0e0cc40f100c00cc0f33032
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  decide +kernel
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 4876645357
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f31f3cc43f31c3cc7c3cc03cc4cf31c0f33c3f000f3303f0000c003f030fc0c3cc
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c833f2fffc73ff13ffc40032f3fc70ff133fc700f1ffcc400f103fc43ff1
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3833cec0f3bc0ce00f38c3cec0338300e00338000e3cfcbf3f2c0038c0ce
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3ccfcff3f3f3fcf03f3c30f3cc3cc00f33cf3bf3cec03cf0fcf
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 8716645357
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fccc0ecfc8ff23c3b0f2c0cb3320cc40300cc03cc03c4cf2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 9996645357
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff23038cf303c703200c03cc0cc4cf2
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 11276645357
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7cd6ea40001d2328100007cb8a06f7537b9ae82dd4dee6ba257537b9ae80000000ca0752900f9ae895d403e6ba2f7500f9ae8015403e6ba00000000180000103a460000000f97142dd403e6ba005537b9ae8
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65b038256a40000e0a5a9000038256a47cd6f2657bf735ba9bdefdcd6ea40550000382d4afdcd6ea4002f735ba9016fdcd6ea657b9f35ba9d4ae7cd6ea4b7b9f35ba9bdee7cd6ea4b7bf735ba9
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24594570153) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x95eedee555805bb7b95562deedee555a57b80f9556d4ae03e5558b7b80f9556bdee03e55595a91f2dec256a403e64d800280f96ba2ab596c2478002c0e950ebab4000247a52d000091e0154d81f49805b80f9556
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ead65bdccb94b4001f32caad65bdccb2ab4001f32c0001f2d817000a001f2aeead0007ccbbab47cb65d8b7565bdd66bdd596f759af750007d662dd4001f59a5750007d66d4a4001f5980003607483
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263025616214) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65bd6f7203e72d81f2d81d2d81c0038000), (unpackWindows 16 3 5 0x94b57568aad5ef795ee5bdf52b80b756a5a94af754aea2dd402a80028000), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24594570153) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263025616214) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 17676645357
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31f3cc40f3130f33c3ccc3cc7c3f000f3303f0000c003f030fc303cc
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc700f103fc7ff31cfcc4ff31003c70ff1
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ce3cf3bc0ce0c038c0ce0cf38f3f2fcfc833f2000c8c032ccfcb000e
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffc30f3003cf00f3cc3cccfff
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 21516645357
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86200000e08054000038246200000e091aa9ef3aa1ad6a7bcea8755a9ef3aa12a347bceb040002de328146a003de7800000003281ad5003de7800000000180000175bc60000000f7614d55003de7800001eec281
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd430001ef0c0028007ba3aa30001ef0d1a80007c5ead50001f17b5540007c5e00007bade5f55a80f744e01507baf4fab5a80f744e2a3403de0b8002dd6f40eaa30000207b50c000081e000a03dd6c91aa80f744e
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf7bade7bac0038000), (unpackWindows 12 3 5 0x2a35a862a8c2355d56b5ad51a86aa8ad5002a00028000), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 22796645357
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2188000038201500000e0918800003822eaa7bcea86b5a9ef3aa1d56a7bcea8405d1ef3ac100007bb0a04ba800f79e00000000ca06b5400f79e00000000060000000f7614d55003de7800005d6f281
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x350c0007bc3000a001ee8ea8c0007bc32ea0001f17ab540007c5ed550001f1780001eeb797d56a03dd1380029eebd3ead6a03dd13805d00f782eaa30000207b50c000081e000a03dd6c8baa80f744e
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bac0038000), (unpackWindows 11 3 5 0x2eb50c55182eabaad6b5a9750d5515aa00028000), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 24076645357
noncomputable def c1940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d2328100007cb8a0797500f9ae8972403e6ba00000003281015403e6ba0b7500f9ae80000000060000044e9180000003e5c52f7500f9ae8
noncomputable def c1940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65b1382000a0001438055000038256a40000e0a5a90000382e5ee7cd6ea65cb9f35ba9016e7cd6ea4b7b9f35ba9bdee7cd6ea752e1f35bc9
noncomputable def c1940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1940tll c1940tlr
noncomputable def c1940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7b80f9556e5ee03e55595a91f2de46016e03e5558b7b80f95560154d89f49b52e00f9936bab4000247b92d000091e2ab596c647800280f96ba
noncomputable def c1940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe4b4001f32c0028007cab2ab4001f32eead0007ccb9724001f59800036274832dd4001f59af750007d66e5d4001f5980001f2d897
noncomputable def c1940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597248275798) c1940trl c1940trr
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743347470) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e72d89f2d89d2d89c0038000), (unpackWindows 17 3 5 0x6a5ce4b57568aad4b97e5ef7bdcb7b80b79724ad4b9755eea2dd402a80028000), c1940t⟩
theorem c1940tll_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tll.values = true := by
  decide +kernel
theorem c1940tlr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tlr.values = true := by
  decide +kernel
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1940tll c1940tlr (by decide +kernel) c1940tll_closed c1940tlr_closed
theorem c1940trl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trl.values = true := by
  decide +kernel
theorem c1940trr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940trr.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597248275798) c1940trl c1940trr (by decide +kernel) c1940trl_closed c1940trr_closed
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743347470) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 25356645357
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x452328100007cb8a0797500f9ae8d72403e6ba00000003281015403e6ba0b7500f9ae8000000006000003629180000003e5c52f7500f9ae8
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438055000038256a40000e0a5a90000382e5ee7cd6ea75cb9f35ba9016e7cd6ea4b7b9f35ba9bdee7cd6ea55ae1f35bc9
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe5ee03e555805b80f95562dee03e555af7b80f955656b803e64d800280f96babab4000247b92d000091e015596c7498aad1f2de46
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe4b4001f32c0028007cab2ab4001f32eead0007ccbd724001f59800065b14832dd4001f59af750007d66e5d4001f5980001f2d897
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3696759903574) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727880974) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7ce5b13e5ad8a40038000), (unpackWindows 16 3 5 0x56b9c96aead155ad72fcbdef7b96f7016fae4b9755eea2dd402a80028000), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3696759903574) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727880974) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 1036645377
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ef3aa90000000ca040001d23281ad5576de7800555db79e02d5576de7831555db79e0c55403de780b5500f79e0ad5403de78000000f77140000000060000038e9180015403de78158800f79e0
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2188000038201540000e0958800003822ab07bceb0715ab6f3aa9562adbceaa6aac1ef3ac12d6adbceaa4002b6f3aa9016adbceaa715a9ef3aa92d6a7bceaa6b5a9ef3aa9562a7bceaa6b5ab6f3aa9
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24325864105) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5addb754e562a03dd53805addb754ead6a03dd53805a80f754e2d6a03dd53b15a80f754eaab003de0d8aac1eee81e0155771f09aaac000081e000a0001438002b8e950ec430000207958800f76ba
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab07bb6f0eaac1eedbc3aab0001ef0c0028007bab2ab0001ef0f10c0007bc3ad547bb71795880007c5e2d547bb717ab550007c5ec56b76dd538b550007c5ec554001f1780005dc7483
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979329176910) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32433026) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e03dcf771eed71d3771c0038000), (unpackWindows 15 3 5 0x18862aac1558562b8ad6b5a96b5016aac4315556aa2d5402a80028000), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24325864105) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979329176910) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32433026) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 1036653397
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032300c800f100fc40fcd0ffc003cc000c00cf00cfc00fcc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 1036669397
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e48ca06f7500f9ae8d5d403e6ba15a900f9ae8000b96e6aa010500f9ae80000000060000065c9180000003e5c5217500f9ae8
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a9000038296a40000e0a0ad1f35bc9bab47cd6f240550000382bdee7cd6ea757b9f35ba900207cd6ea410b9f35ba985ee7cd6ea55ab9f35ba9
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57890837) c1944tll c1944tlr
noncomputable def c1944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x357b80f955656ae03e555810b80f955685ee03e555af7b80f955601547cbb49a0ad00f9936000b972543aead000091ed4b40002478aad00f96ba
noncomputable def c1944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352d0007ccb01547cb73ac0028007cab82b4001f32eead0007ccb56a4001f5981051f2dd6685d4001f59af750007d66d5d4001f5980001f2e483
noncomputable def c1944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254148950) c1944trl c1944trr
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e407c9f2e3e5b97240038000), (unpackWindows 17 3 5 0x6a5abab505695abeaf7bdef0bdc10bab520021abaaf7542ea041402a80028000), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57890837) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944trl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trl.values = true := by
  decide +kernel
theorem c1944trr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944trr.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254148950) c1944trl c1944trr (by decide +kernel) c1944trl_closed c1944trr_closed
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 1036693397
noncomputable def c1945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cb03f203f340cf100fc7003203f303ff000f300cf0000c00f300cfc000f1
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff30ffccc0f30f3380f330c3cccf0e0fc38c00ec3fc8cff20c03830ce
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1945t⟩
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 1036709397
noncomputable def c1946tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339500fbbf0e65403eefc394500fbbf02e5403eefc299500fbbf0000003edc50002edbbba80000000060000040e91800001b72460005500fbbf0
noncomputable def c1946tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3777815000a7ddf2a400000032810000748ca040003923281a65579eefc33955e7bbf0015579eefc39455e7bbf02e5579eefc39955e7bbf0
noncomputable def c1946tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497334004720) c1946tlll c1946tllr
noncomputable def c1946tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ccf77ca9e5333ddf2a55cc9f77ca9000b3ddf2a55ca4f77ca9a6727ddf2a739c9f77ca901727ddf2a794c9f77ca92e727ddf2a799c9f77ca9
noncomputable def c1946tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa7280000e0b2ae1f77cd101540000e095ca000038257333ddf2a4aae1f77cd1a6733ddf2a739ccf77ca9e6733ddf2a68ae1f77cd1
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798007721129) c1946tlrl c1946tlrr
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497365970089) c1946tll c1946tlr
noncomputable def c1946trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaae00fb6ba5728ddde7080555e07e2601547dbb89a8ae00fba36cab8000287b94e0000a1e000a0001438002c0e950e000bb725438aae6ef0a1e
noncomputable def c1946trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x394cde7b55e2e7379ed5795cc80fb55e5729b6ed57805cde7b55ea67203ed57b39c80fb55e017203ed57b94c80fb55e2e7203ed57b99c80fb55e
noncomputable def c1946trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482739767886) c1946trll c1946trlr
noncomputable def c1946trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29956ef3e6ece55bbcf9b95ca0007e6ee5147db79b8b956ef3e6ea654001f9bb3950007e6ece7379ed57b99cde7b55e2e54001f9bb9950007e6e
noncomputable def c1946trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1547db77ccaae6ef3dd3a2b9bbcf74f2ae6ef3dd3a2b8001f74f2ae0007dd300007db920c0028007dab2ab8001f74f94e0007dd3
noncomputable def c1946trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98595971) c1946trrl c1946trrr
noncomputable def c1946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859607766366) c1946trl c1946trr
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116327298) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e7bdb7603edbbbeef3dde07db8fb6edc981d3781c0038000), (unpackWindows 20 3 5 0xe53995728ae155c5733cce739cd3392e73ca6405cab94e6559caa995172ae51402a80028000), c1946t⟩
theorem c1946tlll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlll.values = true := by
  decide +kernel
theorem c1946tllr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tllr.values = true := by
  decide +kernel
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497334004720) c1946tlll c1946tllr (by decide +kernel) c1946tlll_closed c1946tllr_closed
theorem c1946tlrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrl.values = true := by
  decide +kernel
theorem c1946tlrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlrr.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798007721129) c1946tlrl c1946tlrr (by decide +kernel) c1946tlrl_closed c1946tlrr_closed
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497365970089) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946trll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trll.values = true := by
  decide +kernel
theorem c1946trlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trlr.values = true := by
  decide +kernel
theorem c1946trl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482739767886) c1946trll c1946trlr (by decide +kernel) c1946trll_closed c1946trlr_closed
theorem c1946trrl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrl.values = true := by
  decide +kernel
theorem c1946trrr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trrr.values = true := by
  decide +kernel
theorem c1946trr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98595971) c1946trrl c1946trrr (by decide +kernel) c1946trrl_closed c1946trrr_closed
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859607766366) c1946trl c1946trr (by decide +kernel) c1946trl_closed c1946trr_closed
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116327298) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 1036717397
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803f103f3700320ffc003cc000c00cf00cfc000f1
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 2) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 1036749397
noncomputable def c1948tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000e48ca06f7500f9ae8d5d403e6ba15a900f9ae8000b96e6aa011500f9ae80000000060000065c9180000003e5c5237500f9ae8
noncomputable def c1948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15a9000038296a40000e0a2ad1f35bc9bab47cd6f240550000382bdee7cd6ea757b9f35ba900227cd6ea411b9f35ba98dee7cd6ea55ab9f35ba9
noncomputable def c1948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57890965) c1948tll c1948tlr
noncomputable def c1948trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x357b80f955656ae03e555811b80f95568dee03e555af7b80f955601547cbb49a2ad00f9936000b972543aead000091ed4b40002478aad00f96ba
noncomputable def c1948trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352d0007ccb01547cb73ac0028007cab8ab4001f32eead0007ccb56a4001f5981151f2dd668dd4001f59af750007d66d5d4001f5980001f2e483
noncomputable def c1948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2388366678) c1948trl c1948trr
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e407c9f2e3e5b97240038000), (unpackWindows 17 3 5 0x6a5abab515695abeaf7bdef1bdc11bab520023abaaf7546ea045402a80028000), c1948t⟩
theorem c1948tll_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tll.values = true := by
  decide +kernel
theorem c1948tlr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tlr.values = true := by
  decide +kernel
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57890965) c1948tll c1948tlr (by decide +kernel) c1948tll_closed c1948tlr_closed
theorem c1948trl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trl.values = true := by
  decide +kernel
theorem c1948trr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trr.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2388366678) c1948trl c1948trr (by decide +kernel) c1948trl_closed c1948trr_closed
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1949M : Machine 4 := unpackMachine4 1036773397
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003923281ce5403eefc399500fbbf0572803eefc0002edbbba8549403eefc00006ef1180000000006000006dc9180000003edc5259500fbbf0
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x57280000e0a9ca000038292b87ddf3472ae1f77cd101540000e0b39c9f77ca9e6727ddf2a552c9f77ca90000ddde254aa91f77ca996727ddf2a55cc9f77ca9
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce7203ed57b99c80fb55e0154ddde51952c80fb55e967203ed5780551f6ee2692b803ee8db2ae0000a1e000bb725438002eef150ee5380002878aae00fb6ba
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe538001f74c0551f6ddf3000a001f6ae4ae0007dd3cab8001f74d5ca0007e6e54947db79bb3950007e6e2aa5b6ed57a5950007e6ee654001f9b80001f6e483
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6dbb01f6dddf7789f6e3edbb7240038000), (unpackWindows 17 3 5 0x729ccab925715ccf339ce732ce552cab942aa5ccab3954b2a549402a80028000), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 1036781397
noncomputable def c1950tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe48ca040006ef1281e65403eefc15ca00fbbf00000000ca04b2500fbbf0965403eefc000000fb714000000006000006dc9180000bb6eeea339500fbbf0
noncomputable def c1950tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15ca0000382a7280000e0a4ae1f77cd1cab87ddf3440550000382ce727ddf2a799c9f77ca901647ddf2a4b2c9f77ca996727ddf2a55cc9f77ca9
noncomputable def c1950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58161301) c1950tll c1950tlr
noncomputable def c1950trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe67203ed5795cc80fb55e2cb203ed57a59c80fb55ece7203ed57a4ae00fba362ab803edaeb94e0000a1e000bb72543b2ae0000a1e01547dbb898002b777946
noncomputable def c1950trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x394e0007dd301547db77cc0028007dab92b8001f74f2ae0007dd35728001f9b8b251f6de6e9654001f9bb3950007e6ee654001f9b80001f6e483
noncomputable def c1950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24005817694) c1950trl c1950trr
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdb7603edbbb9f6e3edbb7240038000), (unpackWindows 17 3 5 0x729ccab925715ccf339ce732ce4b2cab940165ccab3954b2a2c9402a80028000), c1950t⟩
theorem c1950tll_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tll.values = true := by
  decide +kernel
theorem c1950tlr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tlr.values = true := by
  decide +kernel
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58161301) c1950tll c1950tlr (by decide +kernel) c1950tll_closed c1950tlr_closed
theorem c1950trl_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trl.values = true := by
  decide +kernel
theorem c1950trr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950trr.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24005817694) c1950trl c1950trr (by decide +kernel) c1950trl_closed c1950trr_closed
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 2) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 1036789397
noncomputable def c1951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xddde2540001d232810000e48ca055ca00fbbf0ce5403eefc399500fbbf00000000ca04b9500fbbf0015403eefc292500fbbf0000003edc500000000180000113a46000006dc9180000bb6eeea259500fbbf0
noncomputable def c1951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6ef138257280000e0a9ca0000382cab87ddf344aae1f77cd192b87ddf3440550000382e6727ddf2a659c9f77ca9ce727ddf2a692c9f77ca9e5247ddf2a405c9f77ca92e727ddf2a55cc9f77ca9
noncomputable def c1951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 704085161) c1951tll c1951tlr
noncomputable def c1951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe67203ed57a59c80fb55ece7203ed57a92c80fb55e5728ddde51805c80fb55e2e7203ed57a4ae00fba360155789f8980551f6ee26e5380002878002c4e950e000bb72543b2ae0000a1e2ab9bbc6878aae00fb6ba
noncomputable def c1951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551f6ddf3cab8001f74f94e0007dd32ab8001f74c0001f6e483000a001f6ae4ae0007dd3a4947db79bb9950007e6e5728001f9ba5950007e6ee525b6ed578b950007e6ece54001f9b80005e27483
noncomputable def c1951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1951trl c1951trr
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b6ec07db777dde27db8fb6edc989d3789c0038000), (unpackWindows 21 3 5 0x729ccab92570aae2b99e6739ce659c9739a4b202e55ca7292e6559caa595172aa49402a80028000), c1951t⟩
theorem c1951tll_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tll.values = true := by
  decide +kernel
theorem c1951tlr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tlr.values = true := by
  decide +kernel
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 704085161) c1951tll c1951tlr (by decide +kernel) c1951tll_closed c1951tlr_closed
theorem c1951trl_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trl.values = true := by
  decide +kernel
theorem c1951trr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951trr.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1951trl c1951trr (by decide +kernel) c1951trl_closed c1951trr_closed
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 2) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 1036797397
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x45232810000000ca040003923281e65403eefc259500fbbf0ce5403eefc15ca00fbbf0e49403eefc0002edbbba8015403eefc00005e29180000000006000006dc9180000003edc50b9500fbbf0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29ca000038201540000e095ca000038292b87ddf3455cc9f77ca92ab87ddf3472ae1f77cd1ce727ddf2a4b9c9f77ca996727ddf2a405c9f77ca9000a7ddf2a55c91f77ca9e4b27ddf2a799c9f77ca9
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58161301) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x399c80fb55e967203ed57b39c80fb55ee4b203ed578aae3777946017203ed578b9c80fb55e92b803ee8d80551f6ee260155bbc789b2ae0000a1e000bb725438002de2950ee5380002878aae00fb6ba
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551f6ddf3cab8001f74f94e0007dd32ab8001f74c0006ef1483000a001f6ae4ae0007dd3e4947db79bb9950007e6e5728001f9ba5950007e6e5725b6ed578b950007e6ece54001f9b80001f6e483
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498005091678) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36dd80fb6eefbbc4fb71f6dbc53b7240038000), (unpackWindows 21 3 5 0x729ccab92570aae2b99e6739ce659c9739e4b202e55ca2b92e6559caa595172ae49402a80028000), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58161301) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498005091678) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 2) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 1036709437
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f0f03c000c3f030fc0f003fc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30c3ccf30efcc3833f30c038c0f2f03cbf0cd003c4f0cd300c8330e
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 2) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 1036789437
noncomputable def c1954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcf0fc0f03c0c3f303f0000c3f03000fc0c3f0
noncomputable def c1954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc400f1c0ff0c3fcf0ff300f1
noncomputable def c1954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1954tll c1954tlr
noncomputable def c1954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e000c8c032c0038f0fdcffc4fff1fffc7f0fd
noncomputable def c1954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3003cf00f30c3ccf3cef033833ceccf3bf3ce
noncomputable def c1954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1954trl c1954trr
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1954t⟩
theorem c1954tll_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tll.values = true := by
  decide +kernel
theorem c1954tlr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tlr.values = true := by
  decide +kernel
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1954tll c1954tlr (by decide +kernel) c1954tll_closed c1954tlr_closed
theorem c1954trl_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trl.values = true := by
  decide +kernel
theorem c1954trr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954trr.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1954trl c1954trr (by decide +kernel) c1954trl_closed c1954trr_closed
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 2) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 1036693457
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3f3c00c033c3cf03fc
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33cf032f3c4ccdf334c0e
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 1036709457
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfb8ca040029ef3aa1455003de7a2b5400f79e80000000ca06a8d00f79c0015003de7a000000f7694000000006000001df71802a3403de700b5400f79e8
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b541ef3ae901500000e080541ef3ae92d507bceba51541ef3ae9456a7bcea86b5a9ef3aa12a2a7bcea86a8a9ef3aa12d6a7bcea840068007c5d
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24325864097) c1956tll c1956tlr
noncomputable def c1956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8a80f744e2d6a03dd138a8d000783e016a03dd138a8a80f744e46a0000207aa8d000081e46a00000e08002800040e000a77dd03800000f8536
noncomputable def c1956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8d0007bc3aa34001ef0c0028007ba3000003beead1a80007bc3ad50001f57805400efd5ead6a03dd138b540007d5e4550001f57800500077e2
noncomputable def c1956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192525526094) c1956trl c1956trr
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3644279751554) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df701ee03bc0038000), (unpackWindows 15 3 5 0x15468a8d56b5456a5ad6a8a9515016a8d42b5422a82d5002a00028000), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24325864097) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956trl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trl.values = true := by
  decide +kernel
theorem c1956trr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956trr.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192525526094) c1956trl c1956trr (by decide +kernel) c1956trl_closed c1956trr_closed
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3644279751554) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 1036749457
noncomputable def c1957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0c8c0ef0380f133f4ffc00c03fcfff3cfd
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  decide +kernel
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 1036789457
noncomputable def c1958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c703fc30ff3c3fc30fc3c3f0000c003f0c0fc003fc
noncomputable def c1958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fff1fffc430fdf3fc43ff103fc70ff133fc73ff1
noncomputable def c1958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1958tll c1958tlr
noncomputable def c1958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f38c0cef033803ce0c03800ce300c8000ec003b00ce
noncomputable def c1958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3003cf00f30c3ccf3cef0f3833ceccf3bf3ce
noncomputable def c1958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1958trl c1958trr
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1958t⟩
theorem c1958tll_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tll.values = true := by
  decide +kernel
theorem c1958tlr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tlr.values = true := by
  decide +kernel
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1958tll c1958tlr (by decide +kernel) c1958tll_closed c1958tlr_closed
theorem c1958trl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trl.values = true := by
  decide +kernel
theorem c1958trr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958trr.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1958trl c1958trr (by decide +kernel) c1958trl_closed c1958trr_closed
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 1036653477
noncomputable def c1959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c03f0cfc3ff0
noncomputable def c1959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3fc7ff10f343f1fff00f1c3c73f1
noncomputable def c1959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1959tll c1959tlr
noncomputable def c1959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec33800eff34032c0cb00e
noncomputable def c1959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cffce0f3b3ce3f380f3
noncomputable def c1959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1959trl c1959trr
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tll_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tll.values = true := by
  decide +kernel
theorem c1959tlr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tlr.values = true := by
  decide +kernel
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1959tll c1959tlr (by decide +kernel) c1959tll_closed c1959tlr_closed
theorem c1959trl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trl.values = true := by
  decide +kernel
theorem c1959trr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959trr.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1959trl c1959trr (by decide +kernel) c1959trl_closed c1959trr_closed
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 1036693477
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281855003de782b5400f79e0001a03de7800004df7694000000006000005e6a180000003dda5310400f79e0
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800040e01500000e0918800003826e200000e0ab5a9ef3aa16e207bcea8710a9ef3aa1856a7bcea840001ef3535
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81015425) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5a80f744e6e2003dd13b10a80f744e856a03dd1380541ef37aa8230000207aa8c000081e037000020780dc1ef383e
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdc0007bc3000b79bee8e08c0007bc3aa30001ef0c006de6fc5e8550001f17ab540007c5e001a001f1780028007ba3
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3368328133726) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770089998) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef3bcdf79a80038000), (unpackWindows 13 3 5 0x1b8aa310462b5ac2b5c42adc40006d6a8855188200028000), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81015425) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3368328133726) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770089998) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 1036709477
noncomputable def c1961tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780f9ae82dd403e6ba257500f9ae8bdd403e6ba005500f9ae80000000060000030e9180000003e5e5352500f9ae8
noncomputable def c1961tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a47cd6ea40001d23281000a7cd6ea6f755639ae8d49558e6ba0b755639ae895d558e6ba00000003281
noncomputable def c1961tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907427560) c1961tlll c1961tllr
noncomputable def c1961tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4af1cd6ea55a94735ba9016f1cd6ea6f7b9f35ba9d4ae7cd6ea4b7b9f35ba995ee7cd6ea4002c735ba9
noncomputable def c1961tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001439fa9000038200019ab0e08055000038295ef1cd6ea6f7bc735ba900007cd58f55a90000382
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789140691881) c1961tlrl c1961tlrr
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24594570153) c1961tll c1961tlr
noncomputable def c1961trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56a403e55595a91f358b2bab47cd6518aad66ac91e92b4000247aead000091e03f400024780555587d26
noncomputable def c1961trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95ef58e555b52bd6395562def58e555af7b80f9556d4ae03e5558b7b80f955695ee03e555805bd639556
noncomputable def c1961trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562865494) c1961trll c1961trlr
noncomputable def c1961trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd59ac7598b7566b1d6695d59ac759af750007d66d494001f598b750007d6695d4001f5980078007d66
noncomputable def c1961trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbab59ac732caad66b1ccb92b59ac732eead0007ccb000a001f2acaad0007ccb92b4001f32c0fd0007ccb
noncomputable def c1961trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89683075) c1961trrl c1961trrr
noncomputable def c1961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263057597782) c1961trl c1961trr
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722375950) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x563901f27cd7358e6ac61d3561c0038000), (unpackWindows 18 3 5 0xfd5d5a92b4556af7bcaf72defa95c05bab52001f7baa57516ead49402a80028000), c1961t⟩
theorem c1961tlll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlll.values = true := by
  decide +kernel
theorem c1961tllr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tllr.values = true := by
  decide +kernel
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907427560) c1961tlll c1961tllr (by decide +kernel) c1961tlll_closed c1961tllr_closed
theorem c1961tlrl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlrl.values = true := by
  decide +kernel
theorem c1961tlrr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlrr.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789140691881) c1961tlrl c1961tlrr (by decide +kernel) c1961tlrl_closed c1961tlrr_closed
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24594570153) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961trll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trll.values = true := by
  decide +kernel
theorem c1961trlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trlr.values = true := by
  decide +kernel
theorem c1961trl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562865494) c1961trll c1961trlr (by decide +kernel) c1961trll_closed c1961trlr_closed
theorem c1961trrl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trrl.values = true := by
  decide +kernel
theorem c1961trrr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trrr.values = true := by
  decide +kernel
theorem c1961trr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89683075) c1961trrl c1961trrr (by decide +kernel) c1961trrl_closed c1961trrr_closed
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263057597782) c1961trl c1961trr (by decide +kernel) c1961trl_closed c1961trr_closed
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722375950) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 1036717477
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c803f103f3700320ffc003fc000c00cf00cfc000f1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc0f33303cc30f333c3830cec3fc8c00e0c0383cce
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 1036733477
noncomputable def c1963tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c1963tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd3fc7ff10ff43f1fff00f1c3c73f1
noncomputable def c1963tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1963tll c1963tlr
noncomputable def c1963trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce303bc0e033800efff4032c0cb00e
noncomputable def c1963trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccfcef3383cecf3bfce
noncomputable def c1963tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1963trl c1963trr
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tll_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tll.values = true := by
  decide +kernel
theorem c1963tlr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tlr.values = true := by
  decide +kernel
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1963tll c1963tlr (by decide +kernel) c1963tll_closed c1963tlr_closed
theorem c1963trl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trl.values = true := by
  decide +kernel
theorem c1963trr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963trr.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1963trl c1963trr (by decide +kernel) c1963trl_closed c1963trr_closed
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 1036789477
noncomputable def c1964tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x748ca040029f35ba9bdd403e6ba000780f9ae80000000ca0650500f9ae82dd403e6ba000000f97940000000060000034e9180015403e6ba217500f9ae8
noncomputable def c1964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66ad382000a0001438055000038256a40000e09fa9000038285ee7cd6ea6f7b9f35ba9016e7cd6ea650b9f35ba92dee7cd6ea40001f356bd
noncomputable def c1964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3652902411177) c1964tll c1964tlr
noncomputable def c1964trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7b80f955685ee03e555b52800f9556016e03e555a50b80f95562ab59ab647805555a7d2682b4000247aead000091e03f400024795a91f35836
noncomputable def c1964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ead0007ccb03f4001f32c0028007cab2ab4001f32e0ad0007ccbbdd4001f5980078007d669414001f598b750007d6685d4001f59800055a7483
noncomputable def c1964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968206678) c1964trl c1964trr
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726570254) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3e4f9ae6ad69d3569c0038000), (unpackWindows 19 3 5 0x7eaead415a2ab57bde17b96f7942e02dd5a96a50001f7baa17516ea941402a80028000), c1964t⟩
theorem c1964tll_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tll.values = true := by
  decide +kernel
theorem c1964tlr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tlr.values = true := by
  decide +kernel
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3652902411177) c1964tll c1964tlr (by decide +kernel) c1964tll_closed c1964tlr_closed
theorem c1964trl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964trl.values = true := by
  decide +kernel
theorem c1964trr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964trr.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968206678) c1964trl c1964trr (by decide +kernel) c1964trl_closed c1964trr_closed
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726570254) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 1036797477
noncomputable def c1965tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000d48ca0617500f9ae8bdd403e6ba000780f9ae8015403e6ba350500f9ae80000000060000055a9180000003e5e50b7500f9ae8
noncomputable def c1965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fa90000382000a00014380001f356bd01540000e095a900003822dee7cd6ea617b9f35ba956a07cd6ea405b9f35ba9d42e7cd6ea6f7b9f35ba9
noncomputable def c1965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703814569) c1965tll c1965tlr
noncomputable def c1965trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x217b80f9556bdee03e555805b80f9556d42e03e5558b7b80f955601559ab7498aad1f3583682b4000247aead000091e03f400024795a800f9556
noncomputable def c1965trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f4001f32caad0007ccb82b4001f32eead0007ccb001e001f59800066ad4832dd4001f59a1750007d66bdd4001f5980028007cab
noncomputable def c1965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643474476390) c1965trl c1965trr
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760911118) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7c9f35cd5b56a40038000), (unpackWindows 18 3 5 0xfd5d5a82b4556af7bc2f72defa85c05bab50001f7baa17516ead41402a80028000), c1965t⟩
theorem c1965tll_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tll.values = true := by
  decide +kernel
theorem c1965tlr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tlr.values = true := by
  decide +kernel
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703814569) c1965tll c1965tlr (by decide +kernel) c1965tll_closed c1965tlr_closed
theorem c1965trl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trl.values = true := by
  decide +kernel
theorem c1965trr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trr.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643474476390) c1965trl c1965trr (by decide +kernel) c1965trl_closed c1965trr_closed
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760911118) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 2316645497
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc03f30fc00c3030c0f03fc
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccff038c33f3c70323038cf3
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 8716645497
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0e33cc0f100c033c0ff3032
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 11276645497
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ba8ca040029eb19a144d003d636273400f58d80000000ca0668b00f58b8015003d636000000f5694000000006000001f751802a2c03d62e0b3400f58d8
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x540000382b39c0000e08b341eb19d944d07ac67667341eb19d944e67ac66867399eb19a12a267ac66866899eb19a12ce67ac66840541eb19d9
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24057158049) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x113980f54469ce603d5118a8980f54469a2603d5118b3980f54469a2c0001c7800000f8536000a00010380029f7540e459c0001c7805980f5446
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x268b0007abb001a001f15c00000fbaab459c001eaeca8b0007abb0014001f788a8b000776e44d0001ed5a7340007b56015003eed580028007aa3
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769872919382) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195879957378) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eea03d40038000), (unpackWindows 15 3 5 0x13458a8b4e7344e659ce689951301668b3a73422682cd002a00028000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24057158049) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769872919382) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195879957378) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 17676645497
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff038cf3f3cc0f1c0c8ffc00c03fcfff0c0e
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 18956645497
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33ccc0ef0cfcf303c4ffcfff3cfc00c0cfc0ff3032
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 21516645497
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff3038cf303c40300ff3032
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 24076645497
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c703fc30ff3c3fc30fc3c3f0000c003f0c0fc003fc
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8fff1fffc40032f3fc43ff103fc70ff133fc73ff1
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3803cec0f38c3cec0338c0cec0038300e0033bc0ce
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff0c3cf30f30c3fc00f3ccf38f3cefcf3b00f3
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 25356645497
noncomputable def c1973tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd48ca0715500f79e0563803de7c00000003281015403de780b5500f79e0000000006000006da9180000003dde52b5500f79e0
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe7200000e0aaac1ef3af101540000e095880000382c56a7bceaa558a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa4aac1ef3af1
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1973tll c1973tlr
noncomputable def c1973trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x562a03dd538b5a80f754ead6a03dd53b15a80f754e01547db7098aac00fbe36000bb6a543aaac000081ec738000207805a80f754e
noncomputable def c1973trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e001f77caac0007bc3aab0001ef0f1ce0007bc300007db520c0028007babad54001f17b1550007c5e5638001f9b800000fb6bf
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778731289694) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f73edbb6a40038000), (unpackWindows 15 3 5 0x18e7158e55582ab0ac5715ad6b52d6a02d715556aa2d5402a80028000), c1973t⟩
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tll.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlr.values = true := by
  decide +kernel
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trl.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trr.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778731289694) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 1036645537
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1500000e0916700003829ce67ac6684a899eb19a144e67ac66840541eb19a90000000ca0673400f58d82a1403d636000000f5694000000006000001ead18044d003d636000055a3281
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9a2c001eaed0ab0007abb2a14001ed591340007b569cd0001ed580028007aa344e603d511805400f55362a2603d511a68b000071e000a00010380029ead40e42ac0001c7a73980f5446
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470757864322) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 11 3 5 0x855a68b4e7344e6544ca854e6844d002a00028000), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470757864322) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 1036645557
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc4cff1f3fc40ff1003c700f1c3fc4c3fc00ff303fc30fc0003000fc303f0f0fc3c3fc
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cf00f30c3cff3ceccf38f3ce003cfc0ce0c038c0ce300c8fff1fffc40032c003833ce
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1976M : Machine 4 := unpackMachine4 1036645577
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x748ca06b5500f79e0c41803de7800000003281015403de780b5500f79e0000000006000003ce9180000003dde5215500f79e0
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bbce08055000038256200000e099880000382856a7bceaa6b5a9ef3aa9016a7bceaa710a9ef3aa92d6a7bceaa55881ef3ab1
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x856a03dd53805a80f754ec42a03dd538b5a80f754e2ab07bbe0780555de7c26000af3a543aaac000081e8330000207958800f763e
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cc0007bc3000a001eeacaac0007bc3aab0001ef0f1060007c5e2d54001f17a1550007c5ead54001f1780005de7483
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979231921486) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9eef79d3779c0038000), (unpackWindows 16 3 5 0x83315560aac56b5856a5ad710a80b556218832b5542aa2d5402a80028000), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979231921486) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 1036645597
noncomputable def c1977tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf48ca0715500f79e0561803de7800000003281015403de780b5500f79e0000000006000005de9180000003dde52b5500f79e0
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x158800003822ab07bceac6aac1ef3ab101540000e0b15a9ef3aa9016a7bceaa4b5a9ef3aa9ad6a7bceaa558a9ef3aa9
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703543977) c1977tll c1977tlr
noncomputable def c1977trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc56a03dd53805a80f754e2d6a03dd53ab5a80f754ec33000020780551eefc26000a0001438002dde950eaab00002078aac00f763e
noncomputable def c1977trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30cc0007bc3000a001eeacaac0007bc3aab0001ef0d5860007c5e2d54001f17ab550007c5ec554001f1780001eef483
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480288335182) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1754494141314) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73ddf77a40038000), (unpackWindows 15 3 5 0x18662aac1558562b8ad6b5a96b5016aac3315556aa2d5402a80028000), c1977t⟩
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  decide +kernel
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703543977) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480288335182) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1754494141314) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1100653257
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf032303800d00c00cc03c43cd
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1100653377
noncomputable def c1979tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a80f7ae92d7403deb26b5d00f7ac9d57403deb240006229281000000006000070007c5c0000000ca0400000f7715
noncomputable def c1979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ba9000091ed4a40000e0aba90000382000a00014380029db7ae9ad6a03deba755a80f7ae9aeaa03deba40550000382
noncomputable def c1979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780208667369) c1979tll c1979tlr
noncomputable def c1979trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2baa8007d5e2d6a001f57ab5a8007d5ed56a001f57800000f88bad57400024780029f11d262d74001e4d805d00f8946
noncomputable def c1979trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17403b6f2eb5d0007bcbd574001ef2eba90007bcb2ea4001db880001f11483000a001eeacb5d0007bcb
noncomputable def c1979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294382942) c1979trl c1979trr
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979901999390) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf83e2203b40038000), (unpackWindows 12 3 5 0xd5755ae8b5d00baaeabaad6b5a96b5016b5d480028000), c1979t⟩
theorem c1979tll_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tll.values = true := by
  decide +kernel
theorem c1979tlr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tlr.values = true := by
  decide +kernel
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780208667369) c1979tll c1979tlr (by decide +kernel) c1979tll_closed c1979tlr_closed
theorem c1979trl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trl.values = true := by
  decide +kernel
theorem c1979trr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979trr.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294382942) c1979trl c1979trr (by decide +kernel) c1979trl_closed c1979trr_closed
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979901999390) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1100653457
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc0e33cf032cf34fcdff34c0e
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 1100653477
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c8c0e03c403003f03cd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 1100653577
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000143b526000091e93240000e0ab5a80f7ae901540000e0aba90000382d4aa03deba400000f77152ea403deac40000003281000000006000070007cdc000198a4a0655a80f7ae9
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x255d0007bcbad74001ef2c0028007bab2ea4001d9980001f31483d498001ef2f52a8007d5e956a001f57800000f98baad7400024780029f31d26017403e651ab5a8007d5e
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2567585138974) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cc40038000), (unpackWindows 10 3 5 0x2b5d4aba01755ad655aea552ea5a9300028000), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2567585138974) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 8780661217
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x34ff1ffc43f133c7cf1cfc40f100c43313cc00300cc3330fcc30f1
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332cccb032ff3403230cb3cdf3343cdc33430dcc340cd3334fcd
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33380cec338f0e0c3b30efc38c0e003b00ecfcb0f233c83f23fcbc0e
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3fff3cfccff3033fcf3c3cccf3ff383cecf38fce03cc3f3
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 21580661217
noncomputable def c1984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c4ff000c03f0cfc3ff0
noncomputable def c1984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cd3fc7ff100370cd
noncomputable def c1984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1984tll c1984tlr
noncomputable def c1984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce333b00ec0c8c320038c0e
noncomputable def c1984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff33cfcf303fc0f3cf38fceff3b0f3
noncomputable def c1984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1984trl c1984trr
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tll_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tll.values = true := by
  decide +kernel
theorem c1984tlr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tlr.values = true := by
  decide +kernel
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1984tll c1984tlr (by decide +kernel) c1984tll_closed c1984tlr_closed
theorem c1984trl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trl.values = true := by
  decide +kernel
theorem c1984trr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984trr.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1984trl c1984trr (by decide +kernel) c1984trl_closed c1984trr_closed
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 1100693217
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3cfc8c0e3c3b032ccc80f100c03300f370f2
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 8780701217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf33fccc0ecfc8ff23c3b0f2c0cb33203c40300cc03310f34cf2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 21580701217
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5ed40e9da00000e08002800040e01500000e0a13980f59d99ce603d67661680000382462003d67640001eaa281000003d545400000032810000000060000055ed1800000f68ca0710980f59d9
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84ec001eb0e73b0007ac3000a001ea8e7398007b5600007abda5f10b0007ac3c426001ed58a8c00f583e4620001ed5800280f57aa84ec000207a73b000081e01507abf0da1398007b56
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370207152158) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d5f57b40038000), (unpackWindows 11 3 5 0x546273b4276c42d39ce139e213462002a00028000), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370207152158) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 1100709217
noncomputable def c1988tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x213980f59d9016603d6766d0980f59d92ce603d676400000f56150000000060000000032810000c3a4a0676800f59d9
noncomputable def c1988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84ec0002078002800050eb42c000207a7680000382000b57d6764055000038285a00000e080001eac382
noncomputable def c1988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695495637465) c1988tll c1988tlr
noncomputable def c1988trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84e6001ed5ad098007b562ce6001ed58b3b00f583e016c7ab2078002d587b262da003d5eca7680007b56
noncomputable def c1988trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16c7abeb0e13b0007ac39cec001eb0ed0b0007ac301667abed580005587483000a001eaacb3b0007ac3
noncomputable def c1988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695494662998) c1988trl c1988trr
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695897286686) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a9eaf3d59561c0038000), (unpackWindows 13 3 5 0x4e7684ec59dad0b00b69ce709ccb39da1301673b400028000), c1988t⟩
theorem c1988tll_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tll.values = true := by
  decide +kernel
theorem c1988tlr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tlr.values = true := by
  decide +kernel
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695495637465) c1988tll c1988tlr (by decide +kernel) c1988tll_closed c1988tlr_closed
theorem c1988trl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trl.values = true := by
  decide +kernel
theorem c1988trr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988trr.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695494662998) c1988trl c1988trr (by decide +kernel) c1988trl_closed c1988trr_closed
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695897286686) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 1100717217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33038f0e0ccf332c3c83cd00c00f1c0cb3f2
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 1100733477
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0c8c0ef0383fd3ff7cfc00c0cfc03c7ffd
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 1100773217
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23470000382000a00010380540000382646203ce34631880f38d1651c0000e0800000f35952a1803ce3440000003281000000006000001e6b1800001358ca050c880f38d1
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6468001e6ee31a00079bb8c62001e93800280079a34328001e6eca860007a4e4322001e93a31a000071e43280001c7991a000071e015003cd8b99188007a4e
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702985230) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679ac0038000), (unpackWindows 10 3 5 0x231a3234432918c5918a1912a1802a00028000), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702985230) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 1100789217
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000143a0eb000081e9da00000e08055000038275a00000e080001ead38274e603d6766d0700f59d983a603d676400034e9281000000006000000003281000003d5a5673980f59d9
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3b0007ac39cec001eb0c0028007aab9ce6001ed5800055a748383ac001eb0ed070007b5683a6001ed58002d5a7b269cec000207805b1ead81e2da003d5cd9d398007b56
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008702519326) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d5b569c0038000), (unpackWindows 11 3 5 0x139d9d3b41d6016d39cdd39c1d32da168380028000), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008702519326) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 1100797217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050eb3ac0002079d6800003829ce603d676405500003829da00000e08b6700f59d9b3a603d676400055a9281000000006000000003281000003d5a55d3980f59d9
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74ec001eb0e73b0007ac300007ab520c0028007aabb3ac001eb0ece98007b5674e6001ed5805b00f57369cec00020780029eadb262d9c001ed5a7398007b56
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008702519326) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 10 3 5 0x273b3a76b3ac02da739ba73b3a65b380028000), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 2) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008702519326) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 1164645217
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303383ce03cc3f2003803200c00f1c0c8c0e
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 2508645337
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf3c3b3f23038cf3ccc80f1c0c80cc00c03300f330f2
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 2508645537
noncomputable def c1996tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001038a85000071e429c0000e08000467728101500000e0a94700003820000000ca040061e319c4001918c67100004633bb00000000060000000f3bb00018001e7100001e77281
noncomputable def c1996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294a1e31a462a1518c69190aa1e31a46a52803c6918a851e31a46552878c6918a8500f1a4642a803c691954a0007a46a5280001c790aa0007a46a528001e91954a00f1a46
noncomputable def c1996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462973237022) c1996tll c1996tlr
noncomputable def c1996trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15003c62ac05446318ab000a78c628c0004631617000a001e28c002c6318a3000b18cd178054463154e000a03cd178054000754e552918c691a94a4631a46015078c553800000f1617
noncomputable def c1996trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x154a46318d3a52918c634ca8546318d3552878c634e94a1e318d342a918c634e94a00f18d32a1478c634d0aa00f18d35528001e2ee94a00078bb552803c634d0aa1e318d3
noncomputable def c1996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722896713915) c1996trl c1996trr
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1145219258950) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118cc079c6313c6203c40038000), (unpackWindows 7 3 5 0x14a5154a21542a1402a00028000), c1996t⟩
theorem c1996tll_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tll.values = true := by
  decide +kernel
theorem c1996tlr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tlr.values = true := by
  decide +kernel
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462973237022) c1996tll c1996tlr (by decide +kernel) c1996tll_closed c1996tlr_closed
theorem c1996trl_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trl.values = true := by
  decide +kernel
theorem c1996trr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996trr.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722896713915) c1996trl c1996trr (by decide +kernel) c1996trl_closed c1996trr_closed
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 2) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1145219258950) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 3788693217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf3c3b3f23038cf3ccc83cdc0c80f100c033003370f2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 3788773217
noncomputable def c1998tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001038a86000071e431c0000e0800546319c501500000e0a94700003820014001e7140001e77281000119dca040004633ba80000000060000000f3ba80000000ca040051e319c5
noncomputable def c1998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294a1e31a462a1918c69190ca1e31a46a52803c6918a861e31a46652878c6918a8600f1a46432803c691994a0007a46a5280001c790ca0007a46a528001e91994a00f1a46
noncomputable def c1998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737851143966) c1998tll c1998tlr
noncomputable def c1998trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15003c62cc05446318b3000a78c628c0004631517000a001e28c002c6318a3000b18cd178054463164e000a03cd178054000764e652918c691a94a4631a46015078c593800000f1517
noncomputable def c1998trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x194a46318d3a52918c634ca8646318d3652878c634e94a1e318d3432918c634e94a00f18d32a1878c634d0ca00f18d36528001e2ee94a00078bb652803c634d0ca1e318d3
noncomputable def c1998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165149371) c1998trl c1998trr
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153809193542) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118cc079c6313c6203c40038000), (unpackWindows 7 3 5 0x14a5194a21942a1802a00028000), c1998t⟩
theorem c1998tll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tll.values = true := by
  decide +kernel
theorem c1998tlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlr.values = true := by
  decide +kernel
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737851143966) c1998tll c1998tlr (by decide +kernel) c1998tll_closed c1998tlr_closed
theorem c1998trl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trl.values = true := by
  decide +kernel
theorem c1998trr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trr.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165149371) c1998trl c1998trr (by decide +kernel) c1998trl_closed c1998trr_closed
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153809193542) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 8908645217
noncomputable def c1999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cf3038f0e33cf332c3c80f100c0330c0cb3f2
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  decide +kernel
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 10188645217
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc8c0e33cf03200c033103c4cf2
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 15308645337
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff3c3b3f23038cf3ccc80f1c0c8ccc00c030c3f330f2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 15308645537
noncomputable def c2002tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29e7740ea51c0000e08002800040e01500000e08000000328100013b8ca054a70000382001a78c67100004633bb4001a001e7100004677180000000006000001e77180000003ceed0006c6319c4
noncomputable def c2002tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552878c691a94a1e31a46429478c691954a00f1a46a52803c69194aa1e31a46429403c691954a0007a46a528001e91a94a000071e42940001c7954a000071e52a8001e9194aa00f1a46
noncomputable def c2002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744977422) c2002tll c2002tlr
noncomputable def c2002trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5446318ab2a1403c62ac0541e318ab000a001e28c00000f1697000118c5a5c002c6318a3015003cd578a851e3154e2a1518c553a94a4631a4652a918c691954a4631a462a14001d538054463355e
noncomputable def c2002trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x552918c634e94a46318d3429518c634d54a1e318d3a52878c634d4aa46318d3429478c634d54a00f18d3a52803c634e94a00078bb4294001e2ed54a00078bb52a803c634d4aa1e318d3
noncomputable def c2002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722970286251) c2002trl c2002trr
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1143877081670) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46773cef18cc079c6313c6203c40038000), (unpackWindows 8 3 5 0xa528aa514aa214a2a1402a00028000), c2002t⟩
theorem c2002tll_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tll.values = true := by
  decide +kernel
theorem c2002tlr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tlr.values = true := by
  decide +kernel
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744977422) c2002tll c2002tlr (by decide +kernel) c2002tll_closed c2002tlr_closed
theorem c2002trl_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002trl.values = true := by
  decide +kernel
theorem c2002trr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002trr.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722970286251) c2002trl c2002trr (by decide +kernel) c2002trl_closed c2002trr_closed
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 2) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143877081670) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 21708645217
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2108000061e942000018780029deb40e94180000e08002800040e000af7ad0380003d6328101500000e080003deb180000000006000001deb1800000000ca061060000382
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21081def83e942077be0f912800ef83e842003be0fa50800ef83e2a2403be0fa508000783e44a0001e0f80543def92e015003be4b80541def92e8420001e0f8a89000783e
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178968524318) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x112800077b3842003bdf0e10800077b3000a001de8c002bdef7a39420001decca893def83e000003bd65e5083def83e2a2477be0fa1083def83e44a0f7be0f80003def597
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15077bdf2c0543def7cb9420f7bdf0d1283def7c32a24f7bdf0d1281def7c32a2477bdf0e1081def7c344a003bdf0ca8900ef7c3942077bdf0e1083def7c3
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544769103811) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178999912510) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf7bcef780ef7bd677ac0038000), (unpackWindows 7 3 5 0x54491284a10842002a00028000), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178968524318) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544769103811) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178999912510) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 22988645217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ca0000187800280ef92e000a000103a108000061e94200001878054000038284180000e080001deb2810000000060000000032810000f7aca065060000382
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x942077be0f8b281def83e2ca003be0f805900ef83e842077be0f8059000783e842003be0fa508000783e000af7be4ba108000783e2ca0001e0fa50800ef83e
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702478638) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x842003bdf0e50800ef7c38420001dece50800077b32ca0001decc00000ef5970000f7bd65cb283def83e8420f7be0fa5083def83e0164f7be0f800280077a3
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29def7cb000af7bdf2e5083def7c32ca0f7bdf0c0593def7c32ca077bdf0c0591def7c3016403bdf0e1081def7c3942077bdf0e1083def7c3
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766652643267) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23922145342) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def3bde03bc0038000), (unpackWindows 6 3 5 0x591650942108400028000), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702478638) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766652643267) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23922145342) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
