import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1853M : Machine 4 := unpackMachine4 11107757217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0800c2f033430cd0300800f1003373030000c030303c0c0c0cd
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33300c3c03330ccccf333300fbc03e3c30bf0c2000f8303e
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 11171757217
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c3ccf00f0c0f800c2000f803330300800cd0c334f030000c03030003c40302
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 11427757217
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6bb5ad6d0042e01b5b4006b8dad6d0042e36b5b40d0b80036d0000000006000548000180c392000060006b806d6d0
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x20d6b69740080dada5d000cd6b6974068006da5d0000000ca040028003a25361c000e8940030dada5d
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71862769360) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2036d2f380680074bce000c36d2f38000369381a0000da4cc08002800048e361c00012380030074c2a
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6d270c06c00749bb000c36d270c00000745170020d6d2f3806c0003752000c3a4e18800035b499b
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 861621198) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15246082) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6b6836d003a35ad1b5a01b40018000), (unpackWindows 7 3 5 0x3600680010361c00180028000), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71862769360) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 861621198) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15246082) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 11491757217
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd47000058e351c000e4b40000e4c302000a00016380000003281000000006000558000180a3960000600002800392d
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e518d3000001c985c0004a3189b01a801ca2ec000462948301a8000dd280002529483000114a520c0004631483
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805775922) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x721ca328c6318c6298a5294a40018000), (unpackWindows 5 3 5 0xd4351c00180028000), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805775922) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 10403917217
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c303e00c0c30cd000c0f030003c40c02
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 10467917217
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c030f0c0f8000300c0c00020300800f1000c0f0300c33400c2
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 10659917217
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c30f3cf800230f80033337ff003c7f3000c3c30f3c0fcd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 10979917217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf80330ccc00233343cd3f34c3e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 11043917217
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5637bdf427158def7d09c56000df41315806f7d09c5601bdf4000b8df4cb0002ef7d32c3715800018000000000600055800018001ae01d32c131580037d0
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b6000e3440048e998d104e237be8b4098bdefa2d04e2f7be8b4098806fa2d04e201be8b40028003a2d9c56f7bdf40000000328136e2000e8b40988defa2d
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311506364368) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e201d17980988df45e60000fa32e980003e8cbce026201d17980000e8c302000a00016380030e99a5d0012fa66344009be998d10000fa66974db8800058e
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12f7d191c009bdf464701b601d191c0048df4647002637d191c000007461700014cd266c0030e8cbee0262f7d1798138bdf45e600014cd120c0030074db3
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83900712422) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2565445841) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f4c8e997be837d003a3def1bde01bc0018000), (unpackWindows 9 3 5 0xdb00266dc41388131001200180028000), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311506364368) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83900712422) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2565445841) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 11107917217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c020c00b30020300830cd000c0f030003c730cd
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f30cccc00f00c3cc0330c30b30c20c0f80333
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 11363917217
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf800230f80333337ff003c7f3000c3c30f3c0fcd
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 11427917217
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c333003cf3e0308c3e00ccfcd03c4ccdf3c0030f0c3f30ffc0002
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 10276237217
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf830f3f3400230fbff003c7f3000c3c30f3c0ccd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 10340397217
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdffc003103c7f3000c3c300cc3cf0
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e000cf023f340023008c3e
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 10404397217
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf80033c08cc23f340023008fc2
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 10660397217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c7cf000c3c30fcc3ff0
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e000cf023f340023008c3e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 11044397217
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d333400d3cc40f13037ff000c7f3000c3c30f3c0c31
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f8f3e00cff02f30bc020008c023c0bfc2
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 11364397217
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c7cf000c3c30fcc3ff0
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e00ccf023f340023008c3e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 11428397217
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333433103c400df3c3ff000c3c30fcc0031
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf80330308cc20008c023c08fc2
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 10276557217
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf830f3f3400230fbff003c7f3000c3c30f3c0ccd
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 10340717217
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f30f8fcd0008f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 10404717217
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3433103c4ccdf3c3ff000c3c30fcc0031
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8003003cfc23008f023308c3e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 10660717217
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cc3e3f340023cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 11044717217
noncomputable def c1876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff300ccc0f330fccc03c303f0c0f030000c03030fc0c3fc30
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334f0cd0c3c43cf10033430310f0c7f3f0fc3c3fcf0fffc000f1
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c1876tll c1876tlr
noncomputable def c1876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e3cc08ff02000f8f00203008f3cd0f334fccd3ff34fc02
noncomputable def c1876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c300f0f03c030f3fcf800330f0f8fc3e3ccf80333
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1876t⟩
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  decide +kernel
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trl.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trr.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 11364717217
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3cc3e3f340023cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 11428717217
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc33330f80020308f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 10405037217
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4f3f03ffc000f10fcc0f0f0000c0f0300ccc0fcf0
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3e00c0c030f030c8303e0333433cd0ff34333e
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 10661037217
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0c0323334fcd30f80f1f3c3ff03cc003030c3c30fcc00cd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 10725037217
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0c0cc323334fcd00c8f32
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 11045037217
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf10c33400f1fcfc3fff00c3c43f30fc3c3f030000c0f0300ccc3fcf0
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03333ccf8ff3e00c3c303e3c0f8ffcd03334f3cd030c80c3e
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 11365037217
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ccc0323334fcd30f80f1f3c3ff03cc003030c3c30fcc00cd
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 10277197217
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00c3c0c323c3c8303e003c7f00d000c0f0300ccc430cd
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 10277357217
noncomputable def c1885tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32f48dad6d001e2d6d2f232f480036d0cbd201b5b400788074bc8000000006000548000180cbd200006000788db4bc8
noncomputable def c1885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeda5e914f97b5ada25000e3a5e914f97806da250000000ca040028003a253e5e000e894f978dada25
noncomputable def c1885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501662590672) c1885tll c1885tlr
noncomputable def c1885trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9780744de01f2000df4807c8e977d201f2da5df480038074caa00017a48e08002800048e3e5e0001238003d2f4cca
noncomputable def c1885trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f2d6d24fc07c807493f01f236d24fc00000745173e5ed6d13780038e928e6000eda4a39800052f491f
noncomputable def c1885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071474492638) c1885trl c1885trr
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15246210) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda5c74bd2f46b6836d003a35ad1b5a01b40018000), (unpackWindows 5 3 5 0xf93e5e001c0028000), c1885t⟩
theorem c1885tll_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tll.values = true := by
  decide +kernel
theorem c1885tlr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tlr.values = true := by
  decide +kernel
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501662590672) c1885tll c1885tlr (by decide +kernel) c1885tll_closed c1885tlr_closed
theorem c1885trl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trl.values = true := by
  decide +kernel
theorem c1885trr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885trr.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071474492638) c1885trl c1885trr (by decide +kernel) c1885trl_closed c1885trr_closed
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15246210) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 10405517217
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0cb30cd030c83c32303c7c0f1000c0f030003c430cd
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30ffcc0c030f30c3c3303ff0c8303ecc0f8f303
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 10469517217
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300f00c3c303e303c8c03e0cc0cc0cd0c334f030000c33030003c40c32
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 10981517217
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc30f3cf803230f8c333337ff003c7f3000c3c30f3c0fcd
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 11045517217
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32f48dad6c801ead6caea32f480036c8cbd201b5b2007a8072ba8000000006000548000180cbd2000060007a8db2ba8
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f2395df24f97b5ad92501f2000df24f97806d9250000000ca0400280039253e5e000e494f978dad925
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501662590664) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf97b5b24de3e5e0001238f9780724de3e5e36c93780005e50382000e395e554003b65795500003928e08002800048e
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf2bcb30c07c8db253f01f2d6c94fc0038072cab000ed92ab98000007251700012bca07c07c807253f
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954510054) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33477195721) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd95c72bcaf26b6436c803935ad1b5a01b40018000), (unpackWindows 5 3 5 0xf93e5e001c0028000), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501662590664) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954510054) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33477195721) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 11109517217
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2030c830f20f334f0cd03334fccd003c4f330fccc3f030000c0f0300ccc030cd
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f00c3cf00ffc03c330f00ccc3c3e3f0f8f03e3f3c8303e030f83333
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 11365517217
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3333cccf3e00c8c3e30ccccd03c40cdf3c0030f0c3f30ffc0fcd
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 10277837237
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa95806f9250000c38ca0400280039254ad2f95df20a984af2bb04ad2000df200000003281016a37caec0054de4c81c2a6001caec000049871800000000060005480001800152393207005addf2bb0
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15237c98bc054ddf262f000001c985ca9580724de2a572bc93780004af2617000b261d2380005e4c382000a0001238002be579550152395d704054de575c100003930e08002be4caa6
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727404443941) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7caf2bcaef90df200e52bbc037de4c1c99261c0018000), (unpackWindows 4 3 5 0x2a5602a40028000), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 2) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727404443941) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 10277837277
noncomputable def c1893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c000f03c3c0f330000c0f0303f0c0ff30
noncomputable def c1893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f100fc4f30c3ffc0f00c3f030ff0c
noncomputable def c1893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1893tll c1893tlr
noncomputable def c1893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cbc332f3cc80c320cf343fcdf00cbcc32
noncomputable def c1893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3cfe00c3c3c3ef0fcbcff20c0f830fe
noncomputable def c1893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c1893trl c1893trr
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1893t⟩
theorem c1893tll_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tll.values = true := by
  decide +kernel
theorem c1893tlr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tlr.values = true := by
  decide +kernel
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1893tll c1893tlr (by decide +kernel) c1893tll_closed c1893tlr_closed
theorem c1893trl_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trl.values = true := by
  decide +kernel
theorem c1893trr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893trr.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c1893trl c1893trr (by decide +kernel) c1893trl_closed c1893trr_closed
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 10277837337
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0c03c3cf000c3c30fcc3ff0
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0c3cc3e3cf8cfe3334fcdff300f10fc4032
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 10277837357
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cf3e33f8ffe3f340323034f0d3334c3e
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 10277837377
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc03c3cf000c3c30fcc3ff0
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8cfe3ff80320fc4ccd3f34c3e
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 10277837477
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa958071b550000e38ca040028003b254aeb1b6e360054eedd5cc4aea000e36000000032810173b8db6c0054eece99c017238db6c000059c718000000000600054800018001523b3a6700548edd5cc
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15238d98bc054ee3662f000001d9c5ca958076af62a576ddabd80005b767172a6601dbae8002d9c748e000b1b332980006ece382000b1b6ed940000ece382000a0001238a99db76eba
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727421754197) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8db76ddb71b0e3600ed6dc4038eece1d9d671c0018000), (unpackWindows 4 3 5 0x2a5602a40028000), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727421754197) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 10277837537
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcf0f3f3c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0c3cc3e3cf8cfe3334fcdfff00f10fc4032
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 10277837557
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8cfe3ff80320fc4ccd3f34c3e
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 10277837577
noncomputable def c1900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8cfe3ff80320fc4ccd3f34c3e
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  decide +kernel
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 10277997217
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf830f3f3403230fbff003c7f3000c3c30f3c0ccd
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 10278157217
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf830f0fc803203c8c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 10406317217
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd03c400d0c37ff000c7f3000c3c30f3c0331
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000c0c30c3cff230f8f3230c833233c8f3e
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 10662317217
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c30f30f8fcd00c8f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 11046317217
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0f3003cc3e3f340323cf8f0d03c4c0df3c0030f0c3f30ffc0ccd
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 11110317217
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30c3cc3e3f340323cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 11430317217
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f330f80320fc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 11619277217
noncomputable def c1908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cc3e3334fcd3cfbcf0ffc033000c3c30fcc00f1
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1908t⟩
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  decide +kernel
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 11683597217
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008c00d0c33730cd00cc4c331000c0f030300c400f1
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f0f00f3c0300c3f3003cc308303e0c00c0c03
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 11683757217
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0c308c0f13033430cd00cc4c331000c330303c0c000f1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c3303ccc0c030f0300c3c03300f8303ecc0fb3c03
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 11683917217
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00830c2cc33700f10c334300230cc40331c0cc70031000c0f030300c400f1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030f30c3cc00f0f00f3c0300c3c0c03c300c30030c0f8c003cc00ccc03
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 11684397217
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e000ccc23f34c023c08fc2
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 11684717217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c433103c7cf000c3c30fcc3ff0
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cf8003003cfc23008f023308c3e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 11685197217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00cc400f13c034f031000c0f030000c7f031
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c000f0c03c0003fc0c830f20c0f80c03
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 11685357217
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd56800048e000c01c2aa4002800048e0025073aaa6f7680038250024e73aaa40090e0eaa9355a000e0940000003281000a000e096ad48000180000000006000548000180bb520000602b768003825
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee383aee812a8070bba956e383aeeaf7bc1cebba04aa383aeeab7b8e0ebba956f073aeeaf7bb9cebba04ab073aeea55bb9cebbabdda000123812ab9cebbaadeee73aeeab7bc1cebba
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986747102350) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee01c1cdc00039ca94b956e01c1cdc00041ca91b01aa01c1cdeb7b807073700003828c0eb7b80036c2bdee000db0806a80036c2adee01c2eeaf7b8070bba956e000db080000070517
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadee3839d7ef7b8e0e75f04aa3839d7eb7bc1ce75fbdef0739d7e55b8e0e75f04ab0739d7eb7bb9ce75fbdeee739d7c12ab9ce75f0025073955c0030e0e557956ee739d7e55bc1ce75f
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2476533079) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2567182945210) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x380e0e839ce7380018000), (unpackWindows 12 3 5 0xbdef5bde55b825501aa004af76d6ed355a00180028000), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986747102350) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2476533079) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2567182945210) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 11685517217
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f20c33730cd0c0c80331f0cc40031000c0f030f00c400f1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc30f0c03f300f3c03cfc030003cf0030c0f800030300fc00f
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 11747597217
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c303e0300c30cd000c0f030003c40302
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 11747757217
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c3c303e00308003e0300c00cd0c334f030000c03030003c40302
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 11747917217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0830cd0000800f1000c030303c0c000cd
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00c30003c0c03000f8303e0000c0303
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 11748237217
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f30f80020c08f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 11749197217
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bbed1d4db9eefa05536e418ed1d4db9df62000ecd40028003b354762000ecd418e8154db9eee60001437b1380002810000000ca07b168000180000000006000568000180394e0000a07bbe80008a9
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37ddaa8eed20030aa3bb4b1ddaa8eed2c776002bb491d8800068e001001dbaeb7dd800aed2df620000e08a72800038289ca0000e0bbbe8076db9eefb67536e418e8076db9023a000e364002800068e
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107065724345) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x51d4c63c776002a93f7dd800aa4f023a01d9d1c00000767170001675308fbbe8076747df76000e76b7dd8eceed2c776000e76800c0eceed2c776ea3bb4b7ddba8eed2c7763b3bb480000ece403
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc7763b3a9df7dd8ecea77df76ea3a9dc00c3a8ea77c776ea3a9dc0040ecea77c776aa3a9dfbbed9d476f0030aa3a9dfbbed1d476feefa0551dbc18ed1d476f063b6751dbf7ddaa8ea77
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106972923759) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3282628306) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b59d4a3a805507673a8e551c00280018000), (unpackWindows 15 3 5 0x1ddf418e811ddf778eec00c6fb147620023b139ca789ca53940028000), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107065724345) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106972923759) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3282628306) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 11749357217
noncomputable def c1922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc01c2aa800939ceaba000a0001238d56800048ead5a00012380028003825355a000e096ad480001800000000060005480001800000000ca06b568003825
noncomputable def c1922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a8e0eaba04aa01c2ae80090e0eaba04aa383aaea55a8e0eaba04ab073aaea55ac1ceaba956ae73aaeab5ab9ceaba0025073aaeab5ac1ceaba
noncomputable def c1922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80188598970) c1922tll c1922tlr
noncomputable def c1922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5a80707370000e73a52c00041ce91b01aa01c1cde55a8070737ad6a000db080000e0a303ad6a01c2ae806a80036c2956a000db080000070517
noncomputable def c1922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x255a8e0e757ad6a3839d5eb5ac1ce757000c3839d5c12a8e0e75700250739d5c12ac1ce75704aae739d5e55ab9ce757ad6ae739d5e55ac1ce757
noncomputable def c1922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2476533591) c1922trl c1922trr
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566914509498) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x380e0e839ce7380018000), (unpackWindows 10 3 5 0x2b5acab504aa035400956ad355a00180028000), c1922t⟩
theorem c1922tll_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tll.values = true := by
  decide +kernel
theorem c1922tlr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tlr.values = true := by
  decide +kernel
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80188598970) c1922tll c1922tlr (by decide +kernel) c1922tll_closed c1922tlr_closed
theorem c1922trl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trl.values = true := by
  decide +kernel
theorem c1922trr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922trr.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2476533591) c1922trl c1922trr (by decide +kernel) c1922trl_closed c1922trr_closed
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566914509498) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 11749517217
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03e0c0f8c332300c80332303c8c0cd0c334f030000c33030003c730cd
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30fcc30cc00fcc03c3303ccc0c3c03cc00c0c03cf00c30c3
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 11749997217
noncomputable def c1924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f30f80320cc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  decide +kernel
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 11750157217
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e000c3f20cc80f230f8fcd03c4ccdf3c0030f0c3f30ffc0032
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 11939277217
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3f34c3e3cfbff003c7f3000c3c30f3c0ccd
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 12003437217
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc3fc3030cc0f330fc0c0cc30000c0c0303c0c0fc30
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1fffc00031003c7fcf03fcc3ff30fc3c3f3f0
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c1927tll c1927tlr
noncomputable def c1927trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f830020f008303e3f334f3cd0c334f0cd0f334ffcd
noncomputable def c1927trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0303c030f0cc3c00033f0f8f33e3fcf80c03
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 12003597217
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59d671500016720a040006208281d76800014375330000281000000006000568000180314c0000a040000003281
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x298a0000c0805d0078ec101740559dd405d59d69b9000a000f0d405d01569b9d4f4055a6e753d59d69b9
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3658506832297) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ea6ab3b568ba9800ad5a9ea6002b568002baced229ea60000c08002800068e000aab3b4880028f10d22
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaab3adac00000788172eba002ad4c0003ace4032ea6eb3b56a7a9baced5a2eba000e9880000f10403
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725604289882) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2637781009154) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x78b3ac05587883ace559c00280018000), (unpackWindows 11 3 5 0x5d7753d00ba9ea65d4f53318a6998a53140028000), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3658506832297) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725604289882) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2637781009154) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 12003757217
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1683941f64002800048ea3de3941f4696600039257bde3941f44b478e507d1000a000e494000000328100012518a068c48000180000000006000548000180b3120000601f460003925
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa3e801ca0ccb4b0072833000001c945cb4b000364a00003928c0defa00728337be8000d92a8f78072a422d1e01ca90805a0072b2aa59800012380028e4aa1a7bde01ca90a8fa000364a
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149094261902) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439280018000), (unpackWindows 11 3 5 0x5a5a8fa3df401685a3e8f7bdefa598fa300028000), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149094261902) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 12005037217
noncomputable def c1930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf80033cc8fcd30c8c3e03c7ff000c7f3000c3c30f3c0ccd
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  decide +kernel
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 12005197217
noncomputable def c1931tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33be80008a900014720a0400059c8281cee60001437b138000281000000006000568000180394e0000a040000003281
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa728000382cefb47536e7bbed1d4db9017201db6e7bbe8154db9000a000ecd405c8154db9cefa05536e405cd1d4db9
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4105586084009) c1931tll c1931tlr
noncomputable def c1931trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37ddaa8eed22e76002bb4b7dd800aed22e76aa3bb48002ba8eca2df620000e08002800068e000aaa3b2880028ececa2
noncomputable def c1931trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c815476f000001d9c5cb9d800aa4f000aaa3a99c0000ece403df76ea3bb48b9d80039da0000ea3900c00051d4717
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 798254231250) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2367198069634) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x76a3a805507673a8e551c00280018000), (unpackWindows 12 3 5 0xeefb9df77dd973b0173bec7b139ca789ca53940028000), c1931t⟩
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tll.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlr.values = true := by
  decide +kernel
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4105586084009) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trl.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trr.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 798254231250) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2367198069634) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
