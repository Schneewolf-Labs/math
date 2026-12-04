import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c963M : Machine 4 := unpackMachine4 23873839287
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032000c4300dcc034f00c00000f0000c033f00c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ff00cc003f300fff0f20c3cb30f23c3c8c033
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 2) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 853063287
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3031f0c7f0ccc30f0c00c4c0cf03000c0003c00c03030c
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033333bccec0cccf2f3c80f2f0f4c32c3c8c0e
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 856263287
noncomputable def c965tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc730313c0c403310cc303f0c00000f0000c0300031
noncomputable def c965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f73cf1300f4303d0c3c730f103cc43f31cfcc43cf1
noncomputable def c965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c965tll c965tlr
noncomputable def c965trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b330ecfc38c0ce003c80cf200cf4c33dcc0cb300e
noncomputable def c965trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3300ccc0f3333cc03ce03338cccecf338c3ce
noncomputable def c965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c965trl c965trr
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c965t⟩
theorem c965tll_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tll.values = true := by
  decide +kernel
theorem c965tlr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tlr.values = true := by
  decide +kernel
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c965tll c965tlr (by decide +kernel) c965tll_closed c965tlr_closed
theorem c965trl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trl.values = true := by
  decide +kernel
theorem c965trr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965trr.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c965trl c965trr (by decide +kernel) c965trl_closed c965trr_closed
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 888263287
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3130f7c3df0300310003c003033031
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0cccf2f3c8cfe30c80f2cff4ffdfff70f2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 2113895287
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031f0300cc0003c0030330cc
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cb033003f0f2f0f4c3203c8cf2
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 3393895287
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031f0300cc0003c0030330cc
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cb033003f0f2f0f4c3203c8cf2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 5953895287
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031f0300cc0003c0030330cc
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c033c0cc00fc3c8cf2f0f4c3203cbcf2
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 9793895287
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c4c0ccf033000313c033f00c00000f0000c03000cc
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc003ff0f2300cfc0330c3cb30f2cc0f73032003c8f0f2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 12353895287
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df330031c0c40ccc330c0c0003c00f030ccc
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03f03330cfc3333cbcf2f0c80f2c3c8033
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 17473895287
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031f0300cc0003c0030330cc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3cb03300ff0f2f0f4c3203c8cf2
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 18753895287
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cccf330031f0300cc0003c0030330cc
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cc03fc3c8cf230cbc3203cbcf2
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 23873895287
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf330031f0300cc0003c0030330cc
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3cb03300ff0f2f0f4c3203c8cf2
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 856303287
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38a375b101d8ebbaf54ec4800289d01d80146e94003ddd75b1000f75c98500000002281000000004018938000100000e00098500005d72281
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d91baeb2ceca8a3772e01d8000122c0763aebacb0000ebae47800046eb91e3b120000e0800000453820000b914e08ecaddd772e
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31749762005) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x51bddd7bae401463773aee8dd6ebac0010000), (unpackWindows 4 3 5 0x1d876240038000), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31749762005) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 853111287
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cc0003300ccc00f000003c000c03f00
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c31f0c403dfc300310c3330c3c33031
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f233cbcf230c8f32f0f4f3dfcf40f2
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3f338033033b0ce333b033
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 856311287
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030f0cfc33cc00003c00fc00c0c
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f703d30f7f310cc73313cc403d
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ccf4f3dfcf4f32
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033cccccce3c380cec33bcce
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 859511287
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 862711287
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8303dcc0f730323c033f00c00000f0000c0300031
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fcccc03330cccf3333f0338c033fc3c800ce3033bc033
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 2113919287
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc030c0c0003c000033c0c
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c803303cb0f233cb033
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 5953919287
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f4c32f0300310003c003033031
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0cc00f33cbcf200cf00f
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 12353919287
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8303dcc0f730323c033f00c00000f0000c0300031
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033cf333fcccc00cf00ccc3333fc3c8c033f00cf3333
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 14913919287
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0c4c3df0f7c0c0003c003030031
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff033c3c8cf2f3c80ff
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 16193919287
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0c4c3df0f7c0c0003c003030031
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff033c3c8cf2f3c80ff
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 18753919287
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3df0f4c32f0300310003c003033031
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3f33cbcf2c0cfc3f
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 23873919287
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c830f2cc0f400310c0f730323c333f00c0c330300c00000f0003c033f0cc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ffc0fff00ffc033300fc00fffcfcb33f23cfc803f23c3cbf0f20cfc8c033
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 1025775287
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f303c83310c370333c30fc03030cc000000c00f00031
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 2305783287
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c430d00c703103c7c0c3333cc00000cc03033ccc
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc8cf2f3c80f23c37f0dc3c83f2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 3585783287
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c430d00c703103c7c0c3333cc00000cc03033ccc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc8cf2f3c80f23c37f0dc3c83f2
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 4865783287
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d03c4031c0c70f13330c0cf030cc00000c00f303ccc
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3fc83f2cfcbff233c80f2c3cbf0dcc34f0d00cbcf2
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 8705783287
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03c0f2003430d0fc8ccc00c4cc00000c0030300f1
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 11265783287
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f13037031f33003103c4c0cf030cc00003c00f300ccc
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cff2f3c83f2ffcbc3203cbf0d0c34f0d30c8cf2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 12545783287
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc430d0cc4fcc00c40f10330c0c3c30cc000000c03f00ccc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30fc3cf3333ccf0330fc803330cf3f3
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 15105783287
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d03c4031c0c70f13330c0cf030cc00000c00f303ccc
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcff20fcb3f2ffcb0f233cbf0dcc34f0d03cbcf2
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 17665783287
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d03c4031c0c70f13330c0cf030cc00003c00f303ccc
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3fc83f2cfcbff233c80f2c3cbf0dcc34f0d30cbcf2
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 18945783287
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c430dc0c7ccc00c40f1c333c0c0333cc00000cc03030ccc
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc0ccff2ffc8c330fc8cf2f3c80f23c37f0dc3cb3f2
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21505783287
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fc30d03c83f233300310000cc030300f1
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 24065783287
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f13033c0c0000cc0f300ccc
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb03333cbcf23c37f0d03c83f2
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 25345783287
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc430d0cc4fcc00c40f13330c0c3c303c00000cc03f003cc
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff03fccff0ffcfcccf30fcf3330fcb033c3ccff3
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 1025791287
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330c340f230300003300031
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1025799287
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf33303cb03303cc3313c300313f0000033003c0303030d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1025815287
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f303cb033ccccf0c00c4fc00000cc0303030d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 1025823287
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f303cb033ccccf0c00c4fc00000cc0303030d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1025831287
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc0f20c34032c0cc0313030f0c33000003000f003f0000d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1025839287
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f300cc30d03cb03300c4c0c3c30cc000000c03f00331
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1025855287
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30330cf40f230300003300031
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1032263287
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf4c3d0cf403d33c7cf1c0f4c3100c703130300003303cc0f033c31
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfceff383ce333bccecf380ce33cbcf203cbf3d03f70fdc3cb0ce
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1035463287
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303383ce03c833d00c800e33c403130c4cc00000c00303003d
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1045063287
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0cf40f2c0cccf13c300313f000000c00cc03030ff1
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 1048263287
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0cf40f2c0cccf100c433130300003300fc03c30ff1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 1051463287
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b0330cf433203c803133c4fc00000cc03030ff1
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 1054663287
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13c300310cc4fc000000c03300c0c
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cf0330cf40f20f38333
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 1064263287
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4cf1f3c7c3d30300310000cc0f303c31
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fe3ffbffe03c8cfefcf4cfdf3f7cfe
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 1067463287
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3133c7cf1f300c0c0003c003300031
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec0cfcfe0ff8ffe03cbc3e3cf7f3df0c8cfe
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 1077063287
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4f0c00c4fc00000cc00f00c0c
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc3fe3fc433d03cb033
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 1086663287
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13c300310cc4fc00000cc00f00c0c
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf0330cf40f20ffb333
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 1025871287
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2c0cc0f23cf7f3d33cbc0c00c7cc00000cc0303033d
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 2305879287
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00c4331033030c3c303cc00303c03f000c000003003300c0c
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003f3f33fcc30f33cc0f3c3cc33300cf033cccc3f3
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 3585879287
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf30cc0f2c0cccf300f43cc00c4c0c0000cc0033033d
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 6145879287
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf200cc3310f300310cf4fc03030cc000000c00f00f0c
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3fcc00f0c3ccf30fcc0f30ccf333c3cf3f3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 8705879287
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3c303cc00c4fc000003003300c0c
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 9985879287
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0f300310cc4c0c0000cc03f00f0c
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033ccf3c0cf333c3cf3f3
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 11265879287
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3033c33203cb0330f300310000cc0303033d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 12545879287
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43cc00c43313f00c0c00000c03300f0c
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfccff3033f0f3c0cc333cccccf3
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 15105879287
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2c0cccf30f300310000cc0303033d
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 18945879287
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4031c0c4fcc0f333ccff30ccc03330cc30300003303cc0f033ccc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fc03f33cfcf3c0fcc33f3cb033c3c8f3dfcf40f233cbc33
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 21505879287
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313c303cc00c4fc00000cc00f00c0c
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfccff303ff0f303cb033cccccf3
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 24065879287
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf7fcc0f30fcc00c7c0c3333cc00000cc03033ccc
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff33cfcf3c0fcff2ffcbcf203c8cf20fcb033
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 25345879287
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43cc00c43313f00c0c0000cc00f00f0c
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfccff303fccf3c0cf333c3cc3f3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1025895287
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc33d03cb33300c4c0c3c30cc000000c03f00331
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 2305903287
noncomputable def c1031tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77ad6b6403c2805ad920f0a2d6b430000e002d900077816b640000ecbde050f0a000b430000000004000038002814000eb65e050f0a016b430
noncomputable def c1031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b2e7400000022810000b65ca0400032f728101deb5a2190077816c8643c2805b2570f0a2d6c95c01de05a2190077ad6c864
noncomputable def c1031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033524131400) c1031tll c1031tlr
noncomputable def c1031trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78000058b3be0002d68c0005ee5382000eb465f08003ad997c201e0b5b33440000045382000eb5b2ef40780168cd101e0b5a334400032e5382
noncomputable def c1031trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0b65e97e1492d6b5b301e005b297c0782d6ca5f3be005ad6ce149016b5b33be0b5ad68cef8000b5b38524002d6ccef82d6b5b3
noncomputable def c1031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028646155683) c1031trl c1031trr
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47807389) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xcbdd6cbad6c02d8b5ac0b5800b5ad005a00010000), (unpackWindows 5 3 5 0x1e1401e003bc0038000), c1031t⟩
theorem c1031tll_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tll.values = true := by
  decide +kernel
theorem c1031tlr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tlr.values = true := by
  decide +kernel
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033524131400) c1031tll c1031tlr (by decide +kernel) c1031tll_closed c1031tlr_closed
theorem c1031trl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031trl.values = true := by
  decide +kernel
theorem c1031trr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031trr.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028646155683) c1031trl c1031trr (by decide +kernel) c1031trl_closed c1031trr_closed
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47807389) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 4865903287
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c62975e5b0003800d74895160025d80078a5d796c000ed75e4525458000c24000000004000038002914000e975e4525458000c34
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7925d7dd1000006bae74f2a012ebad8ca804baeb4000000228101e2d75e5b0f18b5d796c8c62d75e5b000035d7281
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411798034796) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78bafb8ca3ca800356ea32a000d5ba000eebee328f2a00095ba8c64975f74400000453820000eb94e0a32a00095ba
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231901aea5f8c6404ba97c07901aea5f3c6406ba97c079012ea5f8c62ebee32a8bc000048301e40001a2cf19012ea5f
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037430667466) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037542718929) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6bae975c0d7012e001a00240010000), (unpackWindows 11 3 5 0x11950f2a46323c6403ca3189e3101e32a2c0038000), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411798034796) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037430667466) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037542718929) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 8705903287
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c4f0c3330fcc3300fc00000c003c00c0c
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3330cf40f20fcb0f3
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 11265903287
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d03c43f13f30f0c3330031ff03cc03f03f000003c003300c0c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0f3cfcf30fc0cc0f20fc8c323cf40fd3ccb333
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 12545903287
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf40f20cc4fcc00c40f10330c0c3c30cc000000c03f00ccc
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 18945903287
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb64ca04000016c99dadac0026d52d6b0009b5400000008a04077016bb4475aa0026d50003ad93714000000004000038002714000e002d8e2d5b0009b54
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ba2002d6cc077016c8cfb5ac0002a9dd6a8000aaf3bac002eabc077000058bb56c0002a9eb6a80004830000c994e0ad5a8000483b5aa000120eb6b0000aa7
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2d9302d8002c0010000), (unpackWindows 8 3 5 0xb5ad5b5ad5b1dd675aa03b80038000), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 21505903287
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4fcc00c40f13030f0c0000cc03f00ccc
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f30fcb033cccf3f3
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 24065903287
noncomputable def c1038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30fc00000cc0f303fc0
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0fc433d3cf4031f330fccff300f1
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1038tll c1038tlr
noncomputable def c1038trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3c8ffd33f7cfd0ff7ffd
noncomputable def c1038trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f3ffcb033cccf3f3
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tll.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tlr.values = true := by
  decide +kernel
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trl.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038trr.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 25345903287
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf40f20cc4fcc00c40f13330c0c3c303c00000cc03f003cc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 1025911287
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f303cb033ccccf0c00c4fc00000cc0303033d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 1025919287
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f303cf0f3c0cc33d03cb33300c4c0c3c303c00000cc03f00331
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 3652967287
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c83cec0cc0310000c0c0330cf1
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 8772967287
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c83cec0cc0310000c0c0330cf1
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 16452967287
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8cf1f3c40f1c0c4c31c3c7cccc330cccf0300000030c0c0330031
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fffcecf38fce00cf0ceffc80cecfc8cf2f3c83f23fc83ce
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 21572967287
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c43cc00c43313030f0c00000c00f000cc
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ffcccf0f303c83cec0cf3f3
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 1096183287
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303340f20f38cf10000c0c00c400d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1096191287
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303c800e0f38cf10000c0c00c40cd
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1096215287
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30f383cd03cb0333fc403133c4c0c00003003c300cd
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1096223287
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30f383cd03cb0333fc433133c4f0c0000c0c00c40cd
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 1096231287
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10034f0c00c4cf13300fc00000c003c00c0c
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30cc80f203343cd00c83ce
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1096255287
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20f38cf10000c0c00c40fd
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 1096263287
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d03f403d33c7cf1c0f703130c7c0c0000c0c00c7c31
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0cf3cef3383ce3f380cec338cf203cb0f2f3c8cce
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1096271287
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd33c7cf103f40310000c0cf033031
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf38fceff38c0ec3c8cf2f3c83ce
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 1096295287
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0ff40f2c0ccff10cc4cf13c300000f00c0c00c40fd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 1099375287
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 1099383287
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 1099391287
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 1099415287
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1099423287
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1099431287
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf10034c0c0000c0000c4032
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1099455287
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf100f4c0c0000c0000c4032
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1099463287
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cec0cc00e00c80f20338c3133c4c0c0000c0000c403d
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1099471287
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4032c0f7cf100f4c3dc0c7c0c00c7c000000c003030cf1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcec0cf3cec3383ce3f3bcf2003b0f2f0c80f233c80ce
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 1099495287
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1000c403310c3c4300c00000300000300330c
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f300f380fce300cc000e000c800f2033c800ce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 1099511287
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b03303c800e0338cf100f4c0c0000c0000c4032
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 8782567287
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcc0cfcccc3cec0cf0f33fc403133c4c0c00003003c300f2
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 15182567287
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cec0cccf10000c0c00c40f2
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 17742567287
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cccf10000c0c00c40f2
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 21582567287
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3f303ff3330f3b033c3ccff10cc4cf13c300000f00c0c00c40f2
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1108967287
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03303c83cecccc03133c4c0c00003003c30ff1
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1112167287
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03303c83cecccc33133c4f0c0000c0c00c4ff1
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1115375287
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313030f0c00c43c000000c03300fc0
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f23fc430d0cc83ce
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1115415287
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0cc80f2c0ccff100c4cf130300003300fc03c3030d
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 1115423287
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0cc80f2c0ccff100c4cf130300003300fc03c3030d
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1115431287
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4f0c00c4cf13300fc00000c003c00c0c
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f20c340320cc83ce
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 1115455287
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cec0cc33d0cc80f230300310000cc03f00cf1
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1115463287
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b0330cf433203c803133c4fc00000cc03030ff1
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1115495287
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13c300310cc4fc000000c03300c0c
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc3ce0cf433203cb033
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1115511287
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc3ce0cc80f2c0ccff100c4cf130300003300fc03c3033d
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 2398567287
noncomputable def c1080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30300c3c0303f0cc0f000fc000003000000f030fc0
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff10c3c4f0f1033c40f310f3300031300c4cf31
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1080tll c1080tlr
noncomputable def c1080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce00f3833ce03f383cf2003c830f2033c803f2
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff3fccc00f03c3fc3f3f00cc0f3330fcccff3
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1080t⟩
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tll.values = true := by
  decide +kernel
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trl.values = true := by
  decide +kernel
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 6238567287
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a071d7800986c863a00261b0077adb786c3bde00261b1ef7800986c000000004000038002814000eda26053af7800986c
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b68780782db7de100000114e080005125382ebe000277871d80009de1000e002db04ef80009de17be000277861890009de1
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57184897) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4b0000120df0c013beca7c30000120fb0c0000483c75e04edf0a18e813b7c23bde04edf09ef7813b7c2ebde04edf08003b6fb7c2
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef8016dc5f862400030bdf0c000b9373c3005b6f4f1d80000c2701e0000162def80000c27ebe0000309c0782db4c27
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47924355) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079329218) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b6eb6d00b6800b6d1200240010000), (unpackWindows 15 3 5 0x10c75f0c4312c761d7c1ef81df001e18ebfaf7bdef3bde03bc0038000), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57184897) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47924355) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079329218) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 10078567287
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40f23cc40f133c4fcc00c4f0c0000c0c3330c31
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f0ccf33303383cec0cf0f3
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 22878567287
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c4ff13330fcc0000c0c3c30031
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f30f3b0330ccf3f3
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 24158567287
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30f0c0000c0cf033f0c
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3c8ff103c4cf1f3c7ff1
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f3bfcec0cfcceffc80ce33383ce
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33fc3cf3f3c0ff33f
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 3684967287
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c703133c4ccc0000c0cf033ccc
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cc3fec3c8cf2f3cb3fe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 16484967287
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103cb03130c4cf13333ccc0000c0cf030031
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcffefffb033c3f83fe33cbcf203fb3fe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1128183287
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf1c0340310000c0cf033031
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcf203cb0f233c83fe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1128191287
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc037cf10034c0d30c4031c0c4c0c0000c00f030cf1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cf3fec3f83fe3ffbcf2c0fb0f2c0c80f233c80fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 1128223287
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30ff8fcd03cb0330c34cf13fc4f0c0000c0c00c4ccd
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 1128231287
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303303c833e0ff8cf10000c0c00c4ccd
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 1128255287
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cc3fef3f40f23ff8cf1f3c7c0c0000c0c00c4cfd
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1128263287
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefffbcfe03c8cfe0ff8cfdf3c7c3df0c4000303003133c7cfd
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 1128271287
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf130f7c3d00c7c310003c003030cf1
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff8ffefff8cfef0c80f2f0fbcfe
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 1128311287
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20ff8cf10000c0c00c4cfd
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 1131375287
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037c3133c7cf130300310003000f000c31
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 1131383287
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0df0300310003c003033031
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fe3ffbffef0f8cfe03c8cf2f3cbcfe
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 1131391287
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034032c037cf10034c0dc0c7c0c00c7c000000c003030cf1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cf3fef3f83fe3ffbcf2f0fb0f2f0c80f233c8cfe
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 1131399287
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf130340310003c003030cf1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 1131415287
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc037f0323c3c7f0f13c037f00c000c4300c00003f0003c03030f1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033f00cc33fe3cffbf3fe3c3fbf0fe3c0fbf03e0c3f803fe
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 1131423287
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c400d30340310003c003030cf1
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 1131431287
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0df034c3200c4cf10003c003033cf1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff8ffefff8cfe00f8c3ef0fbcfe
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 1131455287
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f40310003c003030cf1
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 1131463287
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f40310003c003033c31
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 1131471287
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f40310003c003030cf1
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefffbcfe03cbc3e33f83fe
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 1131511287
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4c3df0f40310003c003030cf1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 15214567287
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffec0cccf1f3c7c0c0000c0c00c40f2
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 21614567287
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c433133c4f0c00003c030303cc
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fff0f30ffb033cccf3f3
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 1140967287
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc0f20ffb33333c40310cc4c0c00003c03c30ff1
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 2424167287
noncomputable def c1109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da95c5d71ae9000972c749a0009d70003a571714000000004024ea0000100000e0009c50ee9000972c
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5c95c6f240772571bc93b5c95c6f2400380095b96b5a95c5d700000002281000095c4a05d2680095b9
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019691341660) c1109tll c1109tlr
noncomputable def c1109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb8ddae8ee900576ba6ba4015dae8ee9012b8b600000114e080002e25382000004ae279ae9012b8b6
noncomputable def c1109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5c04ae51c077012b9473b5c04ae51e4d7000048b3b5ab8ddae9ad6ae376ba01dc000122dd270000a27
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31858063034) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003333819345) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2571025600240010000), (unpackWindows 12 3 5 0x6ba47749d2735ae3b5c03b9d26b5ad3b5a03b40038000), c1109t⟩
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tll.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlr.values = true := by
  decide +kernel
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019691341660) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trl.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trr.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31858063034) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003333819345) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
