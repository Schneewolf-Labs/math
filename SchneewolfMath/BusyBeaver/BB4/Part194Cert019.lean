import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1878M : Machine 4 := unpackMachine4 20501223597
noncomputable def c1878tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e565bc1f90003cdf37b43b525bc1f9000380b07b40000000060000041f5180000137d4600003c1f37b4
noncomputable def c1878tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e5737cdf91795c1f37e43b5337cdf90ed4c1f37e43b537bc1f91395def07e45e577bc1f91395c1f37e4
noncomputable def c1878tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620703119332) c1878tlll c1878tllr
noncomputable def c1878tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xefa8da54076cdf548d000e000da54076800048d3b520000a0400000032810000fa8ca04076c1f548d
noncomputable def c1878tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a7337cd6f5a9cc1f35bdcaf307cd6f5a9cdef05bdcaf202c16f5a9c96f05bdcaf25bc16f72bcdef05bd
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1828717266365) c1878tlrl c1878tlrr
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620760803300) c1878tll c1878tlr
noncomputable def c1878trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e577bdef0579596f7bc14e577bdef0579580b7bc14e560016f057958005bc14e5602def0539596f7bc1
noncomputable def c1878trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b52f9bf354ed4960fcd53b53783f355395be6fccd5e56583f335395de0fccd5e57783f335795be6fccd
noncomputable def c1878trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345824292045) c1878trll c1878trlr
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaf2f9be6bf2bcde0f9af6a72f9be6bc076be6f9a70000f9bea7c076de0f9a76a73783e6bf2bcdef782ecaf25bde0b9a9cdef782ecaf202de0b8000546538201da0016099a9c80b782e6a725bde0b8000160fa9f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486655657405) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5ef72dee02de6fac1f59be707cef7816f00160f9bef07960f000afa8c0018000), (unpackWindows 8 3 5 0xcaf2d4e4076af2b4e5676a40038000), c1878t⟩
theorem c1878tlll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlll.values = true := by
  decide +kernel
theorem c1878tllr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tllr.values = true := by
  decide +kernel
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620703119332) c1878tlll c1878tllr (by decide +kernel) c1878tlll_closed c1878tllr_closed
theorem c1878tlrl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlrl.values = true := by
  decide +kernel
theorem c1878tlrr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlrr.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1828717266365) c1878tlrl c1878tlrr (by decide +kernel) c1878tlrl_closed c1878tlrr_closed
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620760803300) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trll.values = true := by
  decide +kernel
theorem c1878trlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trlr.values = true := by
  decide +kernel
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345824292045) c1878trll c1878trlr (by decide +kernel) c1878trll_closed c1878trlr_closed
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486655657405) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 21781223597
noncomputable def c1879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1ff3c7ff3cfc0c400f1fccf03f3c000c0333c3ccf0ff3c
noncomputable def c1879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4ff3dffcf430fdfc0f4f33dfcfc7fff13c0f7f33d
noncomputable def c1879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1879tll c1879tlr
noncomputable def c1879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffd00fcbf3fd0fff4fffd00ff433fd0f3f4fcfdff3f4f3fd
noncomputable def c1879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcfffcf38ffce3c33bf0ce3cf3bffce
noncomputable def c1879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1879trl c1879trr
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1879t⟩
theorem c1879tll_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tll.values = true := by
  decide +kernel
theorem c1879tlr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tlr.values = true := by
  decide +kernel
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1879tll c1879tlr (by decide +kernel) c1879tll_closed c1879tlr_closed
theorem c1879trl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trl.values = true := by
  decide +kernel
theorem c1879trr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trr.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1879trl c1879trr (by decide +kernel) c1879trl_closed c1879trr_closed
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 23061223597
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1fc3c7fcf1fcfc7f031000c0333c0fcf000f1
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3c338f3ce3ff383cfd3ccf4ff3d0c3f403f2
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 1694823217
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d3fc7cf10fc7ff1fcc73f0f0c70f000c00f00fc00f1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3033f3bfce0c3cccef33bffdf3f4ffd0fc83ce
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 2334823217
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3d3fc7cf10fc7ff1fcc73f0f0c70f000c00f00fc00f1
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3333f3bfce0c3cccef33bffdf3f4ffd0fc83ce
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 2526823217
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f7f3d3fc7cf10fc7ff1fcc73f0f0c70f000c00f00fc00f1
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0fcc33303cc30f3f3bcce0f383f23ff7ffd333bfce
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 2590823217
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3338ff2ffcbccef3f7c3d33f40f100c3c31c3c43f2
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 3870823217
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8cfdf3f40f2c3c4c3d00c3c3103c7c3d
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cccecfc8ff2ffcbcce
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 5534823217
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfcf40fdf0f7ff130f4f3d03c7c31fcc4f3000c0330fcc3cf1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0fcf0f0c30f0c30fff3bcce3f383f23ff7ffd33380c3
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 6174823217
noncomputable def c1887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff43f1f0f4cfdffc3c3100c03f03fc00f1
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c3f3cfcc30ff3380f3fff43f2333b0f3
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1887t⟩
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tl.values = true := by
  decide +kernel
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 7710823237
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f1fffc7f0f1033c7fcf103033f031000c0033003cc000f1
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cf3ce3ff38330f0f3f403f23ccf4ff3d0c3f4f0ce
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 7710823257
noncomputable def c1889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f7cf1fcc40f1ffc4331c0c7c31f0300300030c0c00c7331
noncomputable def c1889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3f38ccef33bfcef3c80f233c8ffd33f7cfdfff43f2
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tl.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889tr.values = true := by
  decide +kernel
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 7710823337
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf40f1f3c7ff1f033c3100c000c3033f31
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cfceff3830f0fc8ccef3f4ffdfff7cce
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 7710823357
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331fc0c4fc31ff0c40031000c00c3003030f031
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f7f3f1fffc7f0f13fcc7ff31003c7fcf1
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83cfd003c8ff3d0f0f4fc3d3ccf430fd
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f0cc3cf3ce3c3383cce3f338ffce
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 7710823437
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dffc4c3d03c7c31fcc7cf130f3f3000f3c3000c0c303cc3c3c
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0fff3bcce3f3830f0fc8ffdfff4cfdfcf40fdf3f4cce
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 7710823477
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3df3c7ff1fcf7c31fcc4c3c00c003cf0f00f1
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3ffcef338fce0c3ff320fcbc32fff4c323cc8cce
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 7710823537
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3103c7ffc0ff0ffcf0c4cfcf0f00fc00f003003c03f030f3cfc
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3f38ccef33bfcefff7cfd3ff7f3dffc7c3d33f43f2
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 7710823557
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf4c3df3c7ff1f0f7c31fcc4c3c00c003cf0f00f1
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3f3bfce0c3c3f23338ffd33f7cfdfff7cce
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 7710823577
noncomputable def c1896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4fc31ff0c4f031000c00c30030f3f031
noncomputable def c1896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f7f3f1fffc7f0f13fcc7ff31003c7fcf1
noncomputable def c1896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c1896tll c1896tlr
noncomputable def c1896trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83cfd003c8ff3d0f0f4fc3d3ccf430fd
noncomputable def c1896trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f0cc3cf3ce3c3383cce3f338ffce
noncomputable def c1896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1896trl c1896trr
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1896t⟩
theorem c1896tll_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tll.values = true := by
  decide +kernel
theorem c1896tlr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tlr.values = true := by
  decide +kernel
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c1896tll c1896tlr (by decide +kernel) c1896tll_closed c1896tlr_closed
theorem c1896trl_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896trl.values = true := by
  decide +kernel
theorem c1896trr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896trr.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1896trl c1896trr (by decide +kernel) c1896trl_closed c1896trr_closed
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 9374823217
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f7ff100f7c3d03c4f31fcc4c3100c0031f0c7cf1
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0cfceff3830f33383f2033bffdf3f4ffd03cbcce
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 10014823217
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3dffc7cf10fc403dfcc7c313cc403100c00f030c40f1
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0fff3bcce3f3833303380f20fc8ffd33f7cfdfff4cce
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 10654823217
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbffd00cbcfdfcf4cfd3ff7ff103c7cf13cc403030c7c31fcc7c3d
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c303003fc0fff3bcce3f380ce303bc0e3338003
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 11294823217
noncomputable def c1900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c3100c00f030c4f31
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff4cfdffc7c3dfcf7cfd
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1900tll c1900tlr
noncomputable def c1900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0ccc00ff03ffcef338fce033800e303bc0e3338033
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tll.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tlr.values = true := by
  decide +kernel
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900tr.values = true := by
  decide +kernel
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 11934823217
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f7cf1ffc7f3100c3c3103c7c3d
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30fff38003333bcce3f3800f
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 12574823217
noncomputable def c1902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd3ff7f3dffc7c3d33f40f1f3c7c3100c00f0fcc43f1
noncomputable def c1902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3ffce00cfcce0fc8cce3f3800f
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tl.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902tr.values = true := by
  decide +kernel
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 14110823217
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cf0f3c00f1
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce3ff7ffd0fcbcce
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15774823217
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdffc7c3dfcf4cf1f3c7f3100c3c3103c4ff1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfffce0c0c33ff3383cefff43f23338fce
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 16414823217
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d33f7ff10fc4ff1f0f40f133c7c3100c00f0fcc7cf1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff383330cffcce0f383f23ff7ffd3338fce
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 16670823217
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcce0fc8cce0cfccfd33c80f100c3c31f0f7cf2
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 20510823237
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f4c3f1f0fc400f1ff333f03100fc43cccf0c300ccc00c300030003c300f030c30fccc
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfcf0ce3ffcbfff2fc3380ff2fcff403f20cff430fd3c3f7f0fd3cff43ff2
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 20510823297
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dffc7c3df3c7f3103c43f1f3300cc3330cf000c00f0f3c3c31
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0fffce00fc33ff3383f23338ffdf3f43fdfff4fce
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 20510823337
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7f3103c7ccc0330cccf0c4f0cf03030c00300300cc00f03033f0c
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3f38ccef33bfcefff7cfd3ff7f3dffc7c3d33f43f2
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 20510823437
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff3bffdf3f4ffdfcf43f1ffc7c3d33f43f2
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 20510823457
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f103c7cf1ffc7cfcf0c40fc00c00f033f3f31
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfffcef338fce0cffffd0fcbcfdfcf4cfd3ff4cce
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 20510823477
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f7c3d0fc7ff1fcf40f1f0c7f3133f003003c00fcf3f3cf1
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fffce00ffc3ff33bf0e333bc0e0fc8c0e3c38fce
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 20510823497
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf43f103c7cf1ffc7cfcf0c40fc00c00f033f3f31
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3fff38c3f0cfcccef33bffdf3f4ffd0fc8fce
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 20510823537
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1fcc7ffcf0c40f10ff0cfcf3f03f000c00f003f0ffc
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3fff3bcce3f3833f0fc8ffdfff4cfdf0f7f3df3f4cce
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 20510823557
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf43f103c7cf1ffc7cfcf0c40fc00c00f033f3f31
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3f3bfce0cfc3f23338ffdf3f43fdfff7cce
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 20510823577
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dff3c7f3f1fffc400f1000c00cfcfc0c7f0f1
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f3cf38ffce0ccfc03f23fcf430fd0f3f4f0ce
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 21790823217
noncomputable def c1917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f4c3df0f4f3d03c7cf100c3c31fcc7ff1
noncomputable def c1917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcfceff3833f0fc8ccef3f4ffdfff7cce
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1917t⟩
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tl.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917tr.values = true := by
  decide +kernel
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 23454823217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f4f3dfcf7cf1ffc7f3100c3c3103c4c3d
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff383030cfcccef3383f2fff40f20338fce
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 24094823217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d33f7c3dffc4c3d3cf40f1f3c7c3100c00f0fcc43f1
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3333f3bfce0cfc0ce33380f23ff7ffd0fcbcce
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 24734823217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff43f2f3f7f3d33f4ffdffc40f1f3c7c3100c0330fcc7c3d
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3c30cfffcef338fce030ff3f
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 25374823217
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23ff7ffd33f7c3dfcf7cfd0fc40f1f3c7c3100c03f0fcc7ff1
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3f30cfffcef338fce03cff3f
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 101223297
noncomputable def c1922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfe3fc83f2cfcbff233f70f1f0f7c3100c3c0c03c7cfd
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  decide +kernel
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 165223297
noncomputable def c1923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f7c3100c3c0c00c40f1
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003ffc8cfef3fb3f203cb0f20fc8ff2
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1923t⟩
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 229223297
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd30c7c3100c0c0cf0300f1
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 293223297
noncomputable def c1925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000fff2cfc8ff233fbcfdf0f4cfd03c4030f033c31c3c43f2
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  decide +kernel
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 421223297
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfef3f40fd33f43f230f7c3103c7c3000c0c30f033c3d
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 1) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 485223297
noncomputable def c1927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00c0fe33f43f233fbc3103c7c0c00c0c0c30c7c3d
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1927t⟩
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 1) c1927t.values = true := by
  decide +kernel
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 549223297
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb003f0c83f233fbc3d33f7c3100c3c0c03c4c32
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 1) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 741223297
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c0c30f0300f1
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8cfef3fb3f233f7cfd0fc8ff2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 805223297
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f4c3100c0c0cf033c31
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 869223297
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3f8ff20fcb3f2ffcbcfdf0f4cfd03c4030f033c31c3c4c32
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 933223297
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c0cf0c70f1
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfecfc8ff2ffcbcfe
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 1061223297
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfef3fbffd0ff4ffd0fc8cfd03c7c3df03003033c3cf0f0c7cfd
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 1189223297
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb033f3c83f233fbc3d33f7c3100c3c0c03c4cf2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 7717223397
noncomputable def c1935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c30fd00fc8f0fefc0c400f1000c0300cfc030f03d
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1935t⟩
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  decide +kernel
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 165223497
noncomputable def c1936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c3f233cbcf233f80f1f0f703100c3c3cf0c4cfd
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1936t⟩
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  decide +kernel
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 229223497
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd30c7c3100c0c3cf0f00f1
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 293223497
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c3cf0c70f1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfecfc8ff2ffcbcfe
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 421223497
noncomputable def c1939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00ccfd0fc8cfef0c40f100c0c3cf0f3c3d
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1939t⟩
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  decide +kernel
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 485223497
noncomputable def c1940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00ccfd0fc8cfe03c4c3d00c3c3cf0c7c3d
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1940t⟩
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  decide +kernel
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 549223497
noncomputable def c1941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03f0f83f230f8cfe33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1941t⟩
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  decide +kernel
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 741223497
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 805223497
noncomputable def c1943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233fbcfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  decide +kernel
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 869223497
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfc320fc8cfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 933223497
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233fbcfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 1125223497
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfcfd0fc8cfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 1189223497
noncomputable def c1947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233fbcfe03c7c3d00c3c3cf0c4cfd
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1947t⟩
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  decide +kernel
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 7717223597
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c7fcf1003c7fffcfc0c7f0f1ff3f03f3cfc3f3f03c000c003300ccf3f3fc
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cf3fe3fff80ccf00fc830fd0f3f4f33dfffc4f03d3fcf4f0fe
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 20517223597
noncomputable def c1949tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13b5e6358ec5ed798d63b17b5d6358ec3bd358d63b13b5d6358ec3bd398d63b17b98000694000f58d62f000066371800000000060000056371803be60001a5000381b98bc
noncomputable def c1949tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdaf600016d5e9dd6355c501df98dd2340038003795000f1b8de5400046e328101de00012357b580002815ed606e63b0ef480002810000000ca04077d63748d
noncomputable def c1949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354392901868) c1949tll c1949tlr
noncomputable def c1949trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ed600377957b5800dde55ed6dcc7754ef4c6b1ddd3bd2dcc77753b5c6b1dd55ed71ac7755e9d81b95c57a7798d57176bde6355c5daf606e57153b5b731dd5
noncomputable def c1949trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de003733f6bd800dccfdaf71ac6abde9db731aafdaf6dcc6abc0003731b9f01df1ac6a9f6bd80059ae00017194e0807780059a600011ac6e7de9dc6b1aaf
noncomputable def c1949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1949trl c1949trr
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761810658757) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x6e731bd637cc6b58d5b98c6b1001b1b8c0018000), (unpackWindows 8 3 5 0xdaf6f4ec077af6b4ed677a40038000), c1949t⟩
theorem c1949tll_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tll.values = true := by
  decide +kernel
theorem c1949tlr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tlr.values = true := by
  decide +kernel
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354392901868) c1949tll c1949tlr (by decide +kernel) c1949tll_closed c1949tlr_closed
theorem c1949trl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trl.values = true := by
  decide +kernel
theorem c1949trr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949trr.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1949trl c1949trr (by decide +kernel) c1949trl_closed c1949trr_closed
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761810658757) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 1326823277
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc83f233f7cf1f0f7cfdc3c7c3103c700c00c303030c4cf1
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cffefffbc0f0ff8cfef3f80fe3fcbff2c3fb3fe
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 1326823477
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c32f3c7c3d33f40f1c3c703c00c3030f0c4cf1
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef03fcfe0ffbff2cfc8ff233fb3fe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 3886823217
noncomputable def c1952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40f100c0c31f0c70f1
noncomputable def c1952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303c0fecfc8ff2ffcb0fe
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  decide +kernel
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 5230823217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3fb003ffcb3f23fc8cfef3f7c3d33f40f100c3c31c3c43f2
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 5870823217
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40f100c0c30f0c70f1
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfec0ccff2f3f43f2cfcbff2
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 10990823217
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33f8c3ef0fbcfef3f7c3d33f7c3100c3c3003c43f2
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 11950823217
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f8003003ccfd0fc80f100c3c31f0f4cfe
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 12590823217
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c00f0f0c43f1
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fcfefff43f233f8033
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 14126823217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfe03c7c3d00c3c30f0c4cfd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 16686823217
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfef0f4cfd00c3c3103c7c32
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 18030823217
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c7c3d33f40f100c3030f0c4cf1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 18670823217
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0fc8cfef3fbc3d33f7c3100c3c3003c7cfd
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 24750823217
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfdf0f7f3df3f40f1f3c7c3100c0330fcc7ff1
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c3f0fcffe33fbcfefffbf3f
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 25390823217
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd03c43f100c03f0f0c7c3d
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33fbcfe0fcccff
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 2613223397
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f7f0fdfc0f7c3f13c0f430fd00fc7f031003c4f3cc000c033ccfcf30c3f1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3c3fbf0fe0fc3c3ff23ffc803f23cff7f3fd03fcbfff2
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 3893223397
noncomputable def c1965t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0c3f403f23c3f800f1000c033ccfc0c4f03d
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1965t⟩
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  decide +kernel
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 7733223397
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc7ff31003c7f3f10ff33f031000c00c300cf33fc31
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c3f8fcfe3fff83cfd3f0f4ff3d0c3f403f2
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 2) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 14133223397
noncomputable def c1967tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f7f0fdfc0f400f13c0f430fdfcf3033cc3cf30f3f0000c033f0fcfc3f031
noncomputable def c1967tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3c3fbf0fe0fcfcfffdffff40ffd3cff7f3fd0fff403f2
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1967t⟩
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967tl.values = true := by
  decide +kernel
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967tr.values = true := by
  decide +kernel
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 2) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 15413223397
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca04ed480002816dda0000a05376e57975c6ddb15e5d70ed4e57975c6ddb95e5d70ed4c57975c4dda02c5d71b7680b175c000e02c5cd00000000180000115e46000006579180000f95e5cd1376c57975c
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b6715e56e5b7980b15b9002a02c56e6edbe5796adbb6f15e5ab5a9be5796ad4de602c56e6edb80b16ad000ebc8da55a9b80b16adbb6e0001a54076800048d01db15e5234076e57948d000e000da55a9bc5796ad
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49427073) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19194e09b76af2bbe500000194e08ed4af2bbe54dda58aef95b76962bbe54ddabcaef95b768005bc5002b95e56e53768005bc54de795e56e5b79c5795b9002b15e56e4ed9e5795b96de795e56e4ed4962bbe5
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2edbaf2e9b7bb6e58ba6dda9baf2e9b701dabcba69c000162ea9f0000bcbaa7da9b962e9b7000058af359a9baf2bccebb6ebcaf33aedb962bccebb6e00162d9a9b962bcce01dabcaf3380002f2bcd6
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809624230) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338357814713) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65798af202c5795962b000abc8c0018000), (unpackWindows 8 3 5 0xbb6ed4ddb76a6ed01da76a40038000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49427073) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809624230) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 2) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338357814713) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 16693223397
noncomputable def c1969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f03dfc0f430fdfcf33f031000c033cc3cf3000f1
noncomputable def c1969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3ffcfc8f0fe00fc833f23cfcbf0fe
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1969t⟩
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  decide +kernel
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 21813223397
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfcf0fe3fff83cfd3fcf430fd00fcbfff1033c7f3f1fc0c400300cf303fcc003c4f03d
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 2613223597
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03fd00fc8f0fe003c4f03d000c033fcfc0c430fd
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 3893223597
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310cff0f3fcfcff0fff0000c00ff00ffc3fff0
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff7f0fd0cff430fd03fc4f03dfc0f4f0fd
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe03fc8f0fefc3fbfffd03ff43ffd3fff403f2
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3c3fcf3ff3fcffef0ff80ffe33ff80fcf
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 7733223597
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc400f1033c43ffc000c00f300cff3f031
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cf0fe3fff83cfd3c0f4ff3d0c3f403f2
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 14133223597
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0c3f403f23c3f800f1000c033fcfc0c4f03d
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 15413223597
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f03dfc0f430fdfcff3f031000c033fc3cff000f1
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff00fc8f0fe0cff4f3fdfcff7f0fe
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 20533223597
noncomputable def c1976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b5337cdf91395cdf37e43b5317cdf91395c5f37e45e5717cdf90003cdf37b44e5602c5f700004df51800000000060000045f5180000e02c5ed179580b17dc
noncomputable def c1976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bea36956a7202c56f4076cdf548dcaee0001a5400380036950000fa8ca04076800048d3b520000a0577680002810000000ca04076c5f548d
noncomputable def c1976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620760803300) c1976tll c1976tlr
noncomputable def c1976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1795be6fccd3b5258bf355395962fccd5e5658bf335395be6fccdcaf337cd6f53958005bc56a7317cd6f72bcc5f35bd6a7337cd6f57958005bc5
noncomputable def c1976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1a9cbe6f9afcaf2f9be6bc076be6f9a76a7258be6bf2bc962f9afcaee00162d8000162fa9f00000194e08000546538201da00162980003e6fa9f
noncomputable def c1976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019180678357) c1976trl c1976trr
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486574646717) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137d62facdf38be602c5f37962f000afa8c0018000), (unpackWindows 9 3 5 0x65796a7395dc076af2b4e5676a40038000), c1976t⟩
theorem c1976tll_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tll.values = true := by
  decide +kernel
theorem c1976tlr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tlr.values = true := by
  decide +kernel
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620760803300) c1976tll c1976tlr (by decide +kernel) c1976tll_closed c1976tlr_closed
theorem c1976trl_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trl.values = true := by
  decide +kernel
theorem c1976trr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976trr.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019180678357) c1976trl c1976trr (by decide +kernel) c1976trl_closed c1976trr_closed
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 2) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486574646717) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 21813223597
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd0cff430fd3c0f7f03d3c3f7f031003c4f3fc000c033fcfcff00ff1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3c3fbf0fe0fffffffd00fc83ffdfcff40ffd3fff40ff2
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 1342823237
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfdc333c3100c000c03300f1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfecfc8ff2ffcbcfe
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 1342823297
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d33f7cfdf0c40f100c00ccc3330f1
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcfe3fcbff233f800f
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 1342823337
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dffc4c3d03c7c31fcc7cf10f300ccc330f3000c0330fcc33cc
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcffffbcfe3ff83cf0fc8ffdfff4cfdfcf40fdf3f4cfe
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
