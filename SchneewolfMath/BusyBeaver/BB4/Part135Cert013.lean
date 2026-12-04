import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1783M : Machine 4 := unpackMachine4 16693059397
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fd0c3f4f0fd3c0f7f00100307f03d3c333f00c0c33030f0000c3f0303c033f0cc
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33ffc0fc303f3c0fc033f3c0f8f0f2fc3c803323c0cbf0320c3cbf03e
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 21813059397
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1fc00400c1fc30430cc000c030f00f3c03ccc
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00cc8f03e3ccf83cfd3c0f4f33d0c3f403fd
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 23093059397
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c0f7f001ff007f3010f030330c000c030f00c03030cc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcfc3e000fc0c3f003c80cf20c3f403fd00cc8f03e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 1333059497
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c33f03fc00f000c3030ccc30f0
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1f3f3c01fc04cc1
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff7cfdf0f7f3d33f43fd
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3ff3ef0f833e3cf8c0f
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 3893059497
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc307c010304c3d33f00fcc3f0cf000c0c30f3c3cfc
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30f8f32fccbc3e0ccbffdc0cb3fdf3f43fd3ff7332
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 14133059497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcf0040fc00c3c3033c0cfc
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3e30fc33233f7cfd0ff4c3e
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 16693059497
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c0103040fc00c3c3033c0cfc
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3e30fc332f3f43fdf0c8c3e
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 3893059597
noncomputable def c1790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fcfcfc03ff00c3f033f0000c030f000fc0f3f0
noncomputable def c1790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4f03dfc00400c103f07f03d
noncomputable def c1790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1790tll c1790tlr
noncomputable def c1790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf323fff7fffd00cc80ffd0cff4f3fdfcff43ffd
noncomputable def c1790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3fc0fefc0f800fe303f803cf
noncomputable def c1790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1790trl c1790trr
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1790t⟩
theorem c1790tll_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tll.values = true := by
  decide +kernel
theorem c1790tlr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tlr.values = true := by
  decide +kernel
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1790tll c1790tlr (by decide +kernel) c1790tll_closed c1790tlr_closed
theorem c1790trl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trl.values = true := by
  decide +kernel
theorem c1790trr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trr.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1790trl c1790trr (by decide +kernel) c1790trl_closed c1790trr_closed
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 7733059597
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc10f3f3f001003043cf0000c00f300c3c030fc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00cc8f03e3fcf83cfd3c0f4ff3d0c3f403fd
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 10293059597
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e9480002010000000c804003ba71dd005d3174e2b00039271dd0000fc9c774000b80938a405d31e4e2900038003690000000006000004693180000f498da4017481d38ac
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12bcf27173905d2024d7152bc9271739002f498d2d52bc80007394af2e9c5ce40004c6db9d000138eee752bc800071105d20001234174c69348d000001b6e7400b80034b5
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86389249) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbba714ed002fc9c53b529cf271e514a7249c794529cba71e51002e49c53b6e95ce2eccdba5338d3336e958004ccd05d3174d714174c7935c5ba56003b336e95ce3cccd
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xbf271a27000049c697ee94ce3c9e6ba56003a79ae95ce2e9e6002ee9c689c0004e3438205d2001269800000643824af2e9c5dc52bcf27177100013190e080004e349de
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1287570003825) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99994121669) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9c7938d23c9c6938ba6074c049f27174e249c6717000e0009498c0018000), (unpackWindows 5 3 5 0x17ba560ba6e948000), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86389249) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1287570003825) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99994121669) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 14133059597
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e00ffc30fd00ff40332fc00400c1000c030f00c3f0f03d
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 15413059597
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e00ffc30fd00ff40332fc00400c1000c030f00c3f0f03d
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 21813059597
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fd0c3f4f0fd3c0f400c103f07f03dfc3f030fc3c3f033f0000c030f00ffc3f001
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3fffc0f80f323c0f803ffffff43ffd3fff7f3fd0cff4f3fd03ff40332
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 23093059597
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff3c0f803ff00cc830fd00ff40ff2003043ffcfc00430fc000c030f00cff0f03d
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 2) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 7739459297
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf004ff03330fcc3cc3f3000c0c30f0c0cf0
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf7f3d03f4c3d0307cc1ff07c3d
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83320ff4ffdfff43f2
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cffe33fbcfe0ffbffe
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 10299459297
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff43fd3ff4cfd0307c3df3f4fccffc0cccf3c0030f0c0cf03fc3c01
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33cffef3f83fefff80fe30fbc3efccbc320cc8f320fc8cfe
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 16699459297
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c0ff000c3c3033c3ff0
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3fd3ff7ffd33f7cfd03070c1f0f43fd
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff230fbc3e0fcb3f2ccc8f32fcc8ff2
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 20539459297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f40c1f0f7cfd3f33ff03333cf000c0cf03fc3c01
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfffffe0ff8ffec0fc0fe33f8c3e0cc83f2f0fbcfe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 7739459397
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f7cc1ff07f3dfc04fccf004ff000c0cf033300c1
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff830f0ff8cfef3f8ffefcfbc3e3cf83f2fff433230f80fe
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 20539459397
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7fc1f3043c1f0f7f013f33c013fc003003c0cf033300c1
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ffbffef3f80fe33f83fe3cf8c3ef0f83323ff7ffd0fcbf3e
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 9019459497
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04cfc00c0cf03fc0ffc
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4f3dff04c3df0f7f3d
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf8c3efff43320fcbc3e
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fffef3f83fe3ffbc0f
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 10299459497
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff7f3dff07c3d33f40c1f007f0133f003033c0ff03ff3cc1
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fffe0ff8ffef03ccfefcf80fef0f83320fc8c3e3cfbcfe
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 15419459497
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff4ffcf004ff000c0cf033f00c1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3fbc3e0fc8c3e03f83fe
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 16699459497
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f7c3d33f43fdf004cfc3ff0cf000c3c303fc00c1
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0fc0fe33f8c3e0cc83f2f0fbcfe
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 20539459497
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f40c1f0f7cfdfff3cfc3ff0ff000c0cf033f3c01
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0fc0fe33f8c3e0cc83f2f0fbcfe
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 21819459497
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff4ffcf004ff000c0cf033f00c1
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3fbc3e0fc8c3e03f83fe
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 23099459497
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff4ffcf004ff000c0cf033f00c1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3fbc3e0fc8c3e03f83fe
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 7739459597
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdfcf4cfdff040c1f307c3df004cfc3ff0cf000c03303fc3f01
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ffbffef3f80fe33f83fe3cf8c3ef0f83323ff7ffd0fcbf3e
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20539459597
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d03043c133f4cfc3ff03f000c0cf03fc3c01
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83fff3f83fe3ffbc3e03f83f2fff433230f8cfe
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 1342659237
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdc307c3d33f700cf007cf000c0cf000300c1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0f80cfc33cf32fcc83323ff7ffdccc8c3e
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 1342659257
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7c3dc304c3d03f7c01c030001f3c003030c0cf000300c1
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff0fbf3230f80cfcccb0320ccbffdcff4ffd00c8f32
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 1342659277
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f70c130f40fdf00400cc030cf000c0c30f3c00c1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc3ef0fb0cf3cc8332cccbffdcff4ffd00cbf32
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 1342659337
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c010304c3d33c000c00c0c30f0c300c
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0f80cf333c33233f7cfd0ff4c3e
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 1342659377
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c010304c3d33c000c00c0c30f0c300c
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc3ef0f80cf30cbc32f3f43fd00c8332
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 1342659437
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f70c130f40fdf00403cc0f0cf000c0c30f3c00c1
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc3ef0fb0cf3cc8332ccc8ffd0ff73fdfff7f32
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 1342659477
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3d03070c133f403cc0f0cf000c3c30f3c3c01
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf30fbc3ec33f3323cc8c323ff7ffd0ccbf32
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 1342659537
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f703cf0040c1f3c0ff000c00f033c003c
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc3e033cccffff4332f3f43fd3ff4c3e
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 4158659217
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03070c130f7cf000c0c3033c3c01
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3ef0f803eccc8f32fccb03e
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f330fcc3003c0cf
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 4798659217
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03070c130f7cf000c0c3033c3c01
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3ef0f803eccc8f32fccb03e
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc0f33cfcf3303c0cf
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 5246659217
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf0f007c3d
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33fc3e000ff32ccc8f3230f800f
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 5374659217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc03c003003c0cf30f8f32fcc8332fff4032cccbc3e
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 5566659217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33dff304f03d0330430c1fc3043cc1fc00430f00f3c00330000c0c03030cc000c1
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3003c0cc3c330cc30fc000c033e3ccf803320f3f403fd3c0fb00c3
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 5886659217
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033c00fc03f0cff0fbf3230fb332fff43323cc8033
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 6014659217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fdc307c010304cf000c3c30f3c3c3d
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf003f00fc33cc3ef0f8f320ccb332fcc8033
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 6206659217
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf0433c13cf07f001f3fc03ff0003040ff000fc033f00c3c00030303c3c0f00f3c0cff0
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fdff3f403fd0f3f4f0fdfc3f4fcfdffcf7f03d3fcf7ffc10ff04ffc13c0f430fd
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3ffcfb00330fcfbf03e03cf8ff3e03ccbfffd00cc83ffdfcff40ffd3fff4f03e
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccf0f33cfccffc33c30cf3c33c0ccf33c3fc00f03c3f0ff3c0fcc0ff33003fcf0f
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcf0fc300), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 7742659257
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f7f3dc307f010307cc1fc3030c3c30cf000c0330f3c3c01
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffcfbc3e3cf80cffcc83323cc8ffdf3f43fdfff4c3e
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 7742659277
noncomputable def c1829tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e1e49eb131f878004c4cee1e001313010e8004c4c000e000da40003ce8b69000000000601f878000180ee1e00006000006a745c0
noncomputable def c1829tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10e92745e00001a9d2171f8792745e0ee1e49d178010eea7ac4c043a49eb131f87ea7ac4cee1fa9eb130000127485c
noncomputable def c1829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4090841508940) c1829tlll c1829tllr
noncomputable def c1829tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b8b800048d00013a2c804174800048d7e2e00012371748000201ee1fa9d178010eea745e0ba5200008040000003201
noncomputable def c1829tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b8bea744ad05d3a9d12b410bea744ad7e2fa9d12b5f8b92744ad000145b6e7417492744ad042e49d12b7b8b92744ad
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 449437) c1829tlrl c1829tlrr
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2166788408800) c1829tll c1829tlr
noncomputable def c1829trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85d33d4f5461748093d51c5d2024f546e94cf53d51c3f13a2eef61dc4e8bbbd002f3a2d2d70fc0003bbd8770000eef6e948093d51
noncomputable def c1829trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x174927a9a605d20012699f8b80049a6ee2e001269b0fc000079200213a2efd4000006438200014590e0a1dc0000792
noncomputable def c1829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3398610271569) c1829trll c1829trlr
noncomputable def c1829trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30fc00937eaee2fa9ea6980080093ed200213d4fb4810bea7a9a67e2e49ea69bb8b927a9a605d3a9ea699f8bea7a9a6
noncomputable def c1829trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21dc4f53a5f8770024e97c0084f53a5fc3f13d4e97c00bcf53a27c3f13d4dfaa1dc4f537ea002e024e89f0fc0093a5f
noncomputable def c1829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2326799136746) c1829trrl c1829trrr
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71825861030) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087021237) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353d127ad4e849d27a980939d1600100018000), (unpackWindows 12 3 5 0x43b0ee30fc77177e2e085c00b8010ee1efc3c1748000), c1829t⟩
theorem c1829tlll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlll.values = true := by
  decide +kernel
theorem c1829tllr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tllr.values = true := by
  decide +kernel
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4090841508940) c1829tlll c1829tllr (by decide +kernel) c1829tlll_closed c1829tllr_closed
theorem c1829tlrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrl.values = true := by
  decide +kernel
theorem c1829tlrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrr.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 449437) c1829tlrl c1829tlrr (by decide +kernel) c1829tlrl_closed c1829tlrr_closed
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2166788408800) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trll.values = true := by
  decide +kernel
theorem c1829trlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trlr.values = true := by
  decide +kernel
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3398610271569) c1829trll c1829trlr (by decide +kernel) c1829trll_closed c1829trlr_closed
theorem c1829trrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrl.values = true := by
  decide +kernel
theorem c1829trrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrr.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2326799136746) c1829trrl c1829trrr (by decide +kernel) c1829trrl_closed c1829trrr_closed
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71825861030) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087021237) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 7742659337
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13c33f0cf004c0cf030cf000c0330003030c
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3cfbf3e033c33230f8cfdf0f7f3d0ff7c3e
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 7742659357
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0010f3c0030c3c0040330000c030300f0c030f0
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff307f0c103307f3013f007fc013cc0400c1
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320c3f43cfd00ff4f33d3c0f43c3d3f0f400fd
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c00cf0c33cfc3e0c0f8f03e0f0f8f33e
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 7742659377
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff304f03d03304f0c1fc304fcc1fc0043cf000c303330000c003300c3c000c1
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf0f33cf33e3c0f8333e0c33c03fd030c80cfd3ccf430fd0f3f40332
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 7742659437
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf40c1f007f01f30433c3cf0cf000c0330f3c3f3c
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3cfbf3e033c33230f8ffdf3f43fdfff7c3e
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 7742659477
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7cc1f0f7f01fcf3c01030433cf3c3c3cfcc0030f0c033033c0f3c
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf3e30fbc3efcf8cf20ccbf32fff7cfd0ff4ffdf0cbcf2
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 7742659537
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3fc033c3cf0cf000c033003c03f0
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04ffc33f3cfc0ff3ffc
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3d0f07fc1f0f4cfd
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf3e0cc8c3ef0fbf3e
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 7742659557
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7cc1fc040c130f4f3cfcf0cf000c03300cf3c01
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3cfbf3e033c33230fbcfd03f4cfd0ff7c3e
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 9406659217
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3df0f433df3040c13304c3d0c04cf0f00433000c0c303cc3f01
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf030cf3efcf80cff0f833230f83fd03f4cfd00c833e
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 10046659217
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013fc3c010c04cf000c0c303cc03f0
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4fc13307cc10f07fc1
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00cbcfdfcf40fd33f43fd
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ff3ef0f833e3cf80f3
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 10686659217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cc1f0f7f3df007f0100c033033c00c1
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cf8f3e0cc8c3ef0fbf3e
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11326659217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d33f7fc1f3043c1f0f7c01fc043f000c0cf03fc00c1
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f33cfbf3e033cc3ef0fbffd0ff4ffd0cc833e
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 11646659217
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc04ff0f004cf000c033003c03f0
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7c3df3043c1ff07f3d
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff3e000fc3efff433230f8f3e
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 11774659217
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c30cf00cc8f03e0300cf03d0c3f7f001000c030f00030403fd
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 11966659217
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83fdfcf4cfd0cc80c1f307c0100c0cf0fc07c3d
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c303fcf8003003c30f
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 12286659217
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f4cfd3cf4c3df0f7f3d0307c01fc04f3000c0c3033c3cc1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0330cccf3e30fbc3efcf8c0f
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 12414659217
noncomputable def c1845tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc307fcc1fcc07f001ff00400c10f3c030f03c3c0fc30000c0f0303ccc0fcf0
noncomputable def c1845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30320f0c803fd0f3f4fcfd0cff7f33d0c3f7fc3dfc0f4fc3d3ccf4f0fd
noncomputable def c1845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1845tll c1845tlr
noncomputable def c1845trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c000f000cc0c330c03ffc3e3ccfbf03e0ccc8f03e3f0fbf33e
noncomputable def c1845trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33ff0cf0c33cf0cf0f33c330f3cc3ffc0f0f03cfc0f00c3ff30f
noncomputable def c1845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1845trl c1845trr
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c1845t⟩
theorem c1845tll_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tll.values = true := by
  decide +kernel
theorem c1845tlr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tlr.values = true := by
  decide +kernel
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1845tll c1845tlr (by decide +kernel) c1845tll_closed c1845tlr_closed
theorem c1845trl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845trl.values = true := by
  decide +kernel
theorem c1845trr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845trr.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1845trl c1845trr (by decide +kernel) c1845trl_closed c1845trr_closed
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 12606659217
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff7cfd0ff7f3dff07c3d33f7cc1fc040c13fc003003c0cf0f0043c1
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f00cc3333cf833230fbc3efcf8c0f
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 14142659257
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010307c3d3033c0c00c3c3033c3001
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0f80ff33fc3320ff4c32f0c8c3e
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 14142659277
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f70c130f40fdf004c0cf030cf000c0c30f3c00c1
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03fcc3ef0fb0ff3cc8332cccbffdcff4ffdc0cbf32
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 14142659337
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3e0ff4332f0fbc3df0040c1303003033c000cf030cfd
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 14142659397
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c010304c3d33c0c0c00c0c30f0c3c0c
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ff0fc0ff30fbc3ef3f43fd0cc803f
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 14142659437
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010304c3c00c3c3033c3c3c
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f43fd0ccbc3e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 14142659457
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30f83fd0ccbc3ef0f7c010304c3c00c0cf0f0f0cfd
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 14142659477
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4c3c00c3c3033c3c3c
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e0ff7c320ccbc3e
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 14142659537
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcf0043fc33f3cfc3ff0c3cf0f03f000c0cf03fc00fc
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e0cc8c3e03fc3fd3ff4cfd0f07c3df3f7ffd
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 14142659557
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0304c3df0f7c3c00c0cf030f3c01
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f43fd0ccbc3e
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 14142659597
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30f83fd0ccbc3ef0f7c010304c3c00c0cf0f0f0cfd
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 15422659217
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f833230f80ff33f4c3df0f7c0100c0cf003043fd
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16702659217
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e0cc8c3e03ffc3d33f7c0100c0cf003043fd
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 18174659217
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3fccfff0ffc0330fc0ff30f8f32fcc8332fff7032cccbc3e
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 18686659217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 18814659217
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc330cc8c3ef0f8c3f
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 19134659217
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83fd0cc8c3e0307c3d00c0cf0f004cfd
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3fbc3330fccff
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 20542659237
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03e0c3fc03fd3c0f430fd00cc803ccfc004000c000c030f00033000c1
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 20542659257
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc80400056eb2010666eadd70000012b7864ca520000804199bab78240000eadd700003d6eb6900000000060000380036900652eade090194bab75c0
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21dd800073900335bae73400c80034b500335bad2d53dd800073900335bae694194bab74ad87760001c44000006dc9d000175b7274199bab74ad
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108582143117) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6438200017590e0b33481d5eddca600757b7733801d5edd9c3a003b7540080095edd4a7a003b75669e800edd54c3a003b75729481d5edd
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x329801d5bf7cce00756fdf29481d5bf7ccd20756fdc00801d5bf74c3a003abba70e800eaee4a7a003abba69e800eaee043a003abb800c8095ba7
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108582161062) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72611810773) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x756e075404a800eadd600100018000), (unpackWindows 14 3 5 0x270ea61d043b34f529e8019066799c32980010065399a72948000), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108582143117) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108582161062) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72611810773) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 20542659297
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40c1ff33c010f07ff00f303f000c0cf03fc0fcc
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc3fccfff3fcc3ef0fbffd0ff4ffd0cc80ff
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 20542659337
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c30303f000c033033c0ff0
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04fcc3c33f0c0f33fcc
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3d0f07fc1f0f4cfd
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcf3e0cc8c3ef0fbf3e
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 20542659357
noncomputable def c1867tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6524add234194aab748d00015bc0804000000320100015b8c804194800048d00004ade190003d6f06900652eade0900038003690000000006000002ab7180000f5b8da432948000201
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13dd80007394f764addce400cd6e34b54f76eaddca400c80034b500335bc12d400cd6f09a54f764addca40005c6dc9d4f760001c44000006dc9d000178372753ddaab7729
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108643710093) c1867tll c1867tlr
noncomputable def c1867trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32948095eddca537557b7529e800edd54a7a001375529ed6eadd54a7b5bbb754199aab75410652eadd50419992b75414f76eaddce419492b75410652aadd504199bab7541
noncomputable def c1867trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x329481d5bf7ca537756fdc00c8095ba74a7a003abb929ed6eeaee00017556f9c1948004aa600335baaa980005c64382ca537757b74000006438200017810e0800cd6eaace
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3475838426845) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1365173303097) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xeadd55b92b7bbaa0756eaa8095ade15bb800756ea00095b8c0018000), (unpackWindows 5 3 5 0x253d00320ca72948000), c1867t⟩
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  decide +kernel
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108643710093) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3475838426845) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1365173303097) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 20542659437
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c010304ffcf3f03fcfff0ff0f0f0cf000c3c300fc0cfc
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03fcffdfff7cfdf0f4cfd0ff4332
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 20542659457
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7ffcf0040c13fc03fc00c0cf00fc0ffc
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3e03fccfffff4332f3f43fd3ff4c3e
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 20542659477
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f40c10f04cfdfff03fc3ff03f000c0cf03fc3c01
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3ff8cfef3f8c3efff4332f0fbffe
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 20542659497
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c10f043fc3ff03f000c0cf03fc3ffc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcff0cc8c3e0ff4ffdfff7c3e
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
