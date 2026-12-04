import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1969M : Machine 4 := unpackMachine4 16278243297
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0cff0303c0c33033cc0ccf033f00c03033300c000c0300c3c0330c0c
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3b330ef0cc8f00efc0380332c0cc8f0c10030700c1fc304c332
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3c0cccc333f0cccf033fc0cfc033fcc38c033cc0cc0333
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f3c0fc333fcccff3cf33f3cfccf3c33ccccf30f3cffcf3
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 16278243337
noncomputable def c1970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3038f0e03cc0c1f307c0100c000cfc04332
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  decide +kernel
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 16278243357
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3c3833230380f3f307f01030400100c000cf004032
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 16278243377
noncomputable def c1972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf0e0cc8c0e03cc0c1f307c0100c000cfc04032
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  decide +kernel
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 16278243397
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0cc80c1f30400e3c04c01f004c0c00c000cf033f01
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ff3cc03ff0fcf33fcccc33fc38033f0cc0f3
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 16278243457
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f30383320038f0e0304f01fc04c0100c003cf007cc1
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 16278243497
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef0380c1f304332f0f3c0100c003c30f3f01
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3f3ccff33fc38c33f0cc0f3
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 16278243537
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f303bfc10cc8f0ef307f01030403c00c00f0f0043c1
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 16278243557
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3038f0e03cc0c1f307c0100c003cfc04332
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 16278243597
noncomputable def c1978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3038f0e03cc0c1f307c0100c003cfc04332
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1978t⟩
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  decide +kernel
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 16281451217
noncomputable def c1979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf0e0cc8c0e03cc0c1f307c0100c0330fc0400d
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  decide +kernel
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 16281491217
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3038f0e03cfcc10037f0100c3c010304332
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 16281571217
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f303803d0cc8f0e0f040c1f307c0100c00f0fc07fc1
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 16284643217
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf0e0038c0e03cfcc100cbf0100c3c010304332
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 16287843217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038f0e0cc800e303bf010307c0100c0c013c07cc1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fcc3ff0fff3303cfc3300ccc333ccfcf3
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 16297443217
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf80f30307cc100c3c01fc04332
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 16303843217
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0cc8c3ef0f80c100c3c01fc07cc1
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcf3f0cff3303ccc3f
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 16310243237
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c300ccf0043f000c033003c000c
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3cf80f330fc332f3043c1ff04c3e
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 16310243277
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1f307c0100c00f00333f01
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc33e0cc803e30f8f3e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 16310243297
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f07f010304cc13007c0100c00f00330f01
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f300fcc3f30f833eff0433200f8f3e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 16310243337
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3e0cc8c3e03cff0103040cc00c0330f007cc1
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 16310243357
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cf833230f80f3f307f010307c0100c00cc0c04032
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 16310243377
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e03cc0c1f307c0100c00ccfc04332
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 16310243397
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc307f001003040ccc000c00cf00c3303ccc
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8f3c1fcf07fcc1fc3043cc13f30403c1
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1992tll c1992tlr
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcf33f0fcfc033f0f3ccf03f0ccfc30f33fcf803333ccf8f03e00cf8333e0fcf80cf3
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 16310243477
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e03cc0c1f307c0100c00fcfc04332
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 16310243497
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e03cc0c1f307c0100c00fcfc04332
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 16310243537
noncomputable def c1995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f30fbfc10cc8f3ef307f0103040fc00c03f0f0043c1
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  decide +kernel
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 16310243557
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cf833230f80f30f040c1f307c0100c00fcfc07fc1
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 16313491217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3e0cc8c3e03cc0c1f307c0100c0330fc040cd
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 16313571217
noncomputable def c1998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f30f80fd0cc8f3e0f040c1f307c0100c03f0fc07fc1
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  decide +kernel
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 16319851217
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc13f07f010304cc1c3c33f000c3030ccc3c01
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f330fcf3f30f833e3034f0d0cc8f3e
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 17545451217
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc33ff033ccf30e3c338333f3cccbc00d00cc800c1000c30030f0304f0f2
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 2) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 17558243237
noncomputable def c2001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320304cc13f073f0303333000c3030c3c0f0c
noncomputable def c2001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03ccc3f3cfff0ef33bc0ef3cbff20c3bfce
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tl.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001tr.values = true := by
  decide +kernel
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 17558243337
noncomputable def c2002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f0c00c000c30300c1
noncomputable def c2002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc0f3f03bf0ef338c3f
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tl.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002tr.values = true := by
  decide +kernel
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 17558243377
noncomputable def c2003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8332fcc80c100c0c0c3c33c32
noncomputable def c2003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc0f3f03bf0ef338c3f
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2003t⟩
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  decide +kernel
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 17558243457
noncomputable def c2004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332fc040c1f304c01f004c3c00c003c3cf0f01
noncomputable def c2004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03ccc3f3cfcf0efc38c0ef3c800ef03bcce
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tl.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004tr.values = true := by
  decide +kernel
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 17558243537
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc83c1f0c83323cf00fc00c03f030f00c1
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccfff33bfceffcbc0efc380f3
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 17558243577
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c8332fcc8f3c00c033030f00c1
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc0f3fc380cef338c3f
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 17574243297
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfff33ff033ccf033fc0cc333ff00ccf0f23c3f800c1000c3f00c00ccb3033
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 17574243337
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc33ff3c3c8f0fe033cff00c00304300c000c0000c3c0300332
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 17574243497
noncomputable def c2009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff033033cc333f00cc8f0f2000c3f03c00304f0fe
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2009t⟩
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 2) c2009t.values = true := by
  decide +kernel
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 17574243537
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc003043ffcfcff00ffc3fff3f0fc0cff3f03c000c00ff03c3f0f3fc
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc333f3fff80cf30fcfcfff23c3f8f0f200cc80f323cfc8f3fe
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 17574243577
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3c3f80cf30ccfc0332000c3f03c00304f0f2
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 2) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 17577451217
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff033cc333ffccf8333e3ccf8f0fe00ccbf0c1fc03400c1000c3c0303c304f0f2
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 2) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 17590243237
noncomputable def c2013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333030ccc300cc0fc000c00c033003c300c
noncomputable def c2013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc83c1cf07c32ff300c10f333cc3f330c1
noncomputable def c2013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2013tll c2013tlr
noncomputable def c2013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff3ef3fbffe30fbc3efccbcf2ffc8f3e
noncomputable def c2013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff33ffcff3cfff3ff3ccc3ff0fc0ff
noncomputable def c2013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2013trl c2013trr
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tll_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tll.values = true := by
  decide +kernel
theorem c2013tlr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tlr.values = true := by
  decide +kernel
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2013tll c2013tlr (by decide +kernel) c2013tll_closed c2013tlr_closed
theorem c2013trl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013trl.values = true := by
  decide +kernel
theorem c2013trr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013trr.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2013trl c2013trr (by decide +kernel) c2013trl_closed c2013trr_closed
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 17590243337
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c8332fcc8fcc00c030c33300c1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffffef0fbf3ef3f80f3
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 17590243377
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc320ccbf323f300c100c00f033303c1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccfff3fbffef0f833efcf80f3
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 17590243537
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc83c1f0c83320ff0ffc00c03f033f00c1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccfff3fbffeffcbc3efcf80f3
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 17590243577
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc320ccbf323ff00c100c03f033f03c1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0ffbffef0fbf3ef3f80f3
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 21379075257
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cc303ffc0cc30333c0cc00f300cc8000d00c340ccc000c000cc003040033
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 2) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 21379131257
noncomputable def c2019tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03333f00ffc003f0000c330300c3c033f0
noncomputable def c2019tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3073fcc3000733cccc3300ccc0cf303fcc
noncomputable def c2019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2019tll c2019tlr
noncomputable def c2019trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff4c0fd300f4033d03cf403fd
noncomputable def c2019trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc3f3f003fc0cf3cc0c8033203cc8333f
noncomputable def c2019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2019trl c2019trr
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c2019t⟩
theorem c2019tll_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tll.values = true := by
  decide +kernel
theorem c2019tlr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tlr.values = true := by
  decide +kernel
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2019tll c2019tlr (by decide +kernel) c2019tll_closed c2019tlr_closed
theorem c2019trl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trl.values = true := by
  decide +kernel
theorem c2019trr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019trr.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2019trl c2019trr (by decide +kernel) c2019trl_closed c2019trr_closed
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 21379147257
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d0cf40c100c03f003303c1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f03fc0f33cc8cf23fc8c3f
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 21385443277
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f003830e03cc0c100c800100c00cc0c04332
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 21391843277
noncomputable def c2022t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cc303ffc0cc30333c0cc00f300c380332000380ccc000c000cc003040033
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2022t⟩
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  decide +kernel
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 21417443277
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00f833e03cc0c13304c0100c00cc3c04332
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 21420643277
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c320cc80c100c03f003303c1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f03fc0f33fc803e0cf8c3f
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 21379043397
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303043c10cc8ccc00c00f00330fcc
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3f33ccff330fc33f
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 21379059437
noncomputable def c2026tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c0c0f3303c3c0f0f0f0000c0f030fc0c3f0f0
noncomputable def c2026tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fc303f3c0fc0c3f000fccccf0f33cfccf300fc
noncomputable def c2026tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2026tlll c2026tllr
noncomputable def c2026tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfc0f3f33cfc3f3f0ccfcfc3f00cfcc33f3ccfc
noncomputable def c2026tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdf0034c0cdf0337000dc000400c1c0304c00d
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c2026tlrl c2026tlrr
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2026tll c2026tlr
noncomputable def c2026trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032fcf340032c00cb33cd3c337f0cd0cf34f3cd
noncomputable def c2026trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c03ccc0f3f03cfc33200ccb033230cc800f3
noncomputable def c2026trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2026trll c2026trlr
noncomputable def c2026trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3f33cc3cf3cf3cf0cf33c3cff0f3033ccccf3
noncomputable def c2026trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccff333f3ccfff03f0c0ff303f3c0fc333f
noncomputable def c2026trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c2026trrl c2026trrr
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2026t⟩
theorem c2026tlll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlll.values = true := by
  decide +kernel
theorem c2026tllr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tllr.values = true := by
  decide +kernel
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2026tlll c2026tllr (by decide +kernel) c2026tlll_closed c2026tllr_closed
theorem c2026tlrl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlrl.values = true := by
  decide +kernel
theorem c2026tlrr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlrr.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c2026tlrl c2026tlrr (by decide +kernel) c2026tlrl_closed c2026tlrr_closed
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trll.values = true := by
  decide +kernel
theorem c2026trlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trlr.values = true := by
  decide +kernel
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2026trll c2026trlr (by decide +kernel) c2026trll_closed c2026trlr_closed
theorem c2026trrl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trrl.values = true := by
  decide +kernel
theorem c2026trrr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trrr.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c2026trrl c2026trrr (by decide +kernel) c2026trrl_closed c2026trrr_closed
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 21379075437
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04f3cffc0c3c03f3cf00fc3f3000c3c3033c0ff0
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3cfc0ffc3ff03f30fc3320f34fcd03cf33f
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 21379091437
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cc80f330fc3cd03f00c13334fcd
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 21379099437
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc0320c34ccd3f34332
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 21379115437
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3c3cf00f000c3c30fcc3cf0
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc3320f04ccd3f340f3
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 21379171437
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffffd0cc80f333f7cfd3ff3ffc0304ffd
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 21379179437
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcffd0f04cfd0ff4332
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 21379195437
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3c3cf3cf000c3c30fcc03f0
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfc3320f04cfd3ff40f3
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 21379059457
noncomputable def c2034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c03f003f3301
noncomputable def c2034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf323c34c320cc80f3
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2034t⟩
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tl.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034tr.values = true := by
  decide +kernel
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 21379075457
noncomputable def c2035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cf303ffc0cf30333c0ccc0f300ccb300d0cc340cfc000c0c0fc00304c033
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2035t⟩
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  decide +kernel
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 21382243477
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10fc33f003f00f000c3030ccc30f0
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c380f330fcc0e0f04fc10cc830e
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 21385443477
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c03f003f3301
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0e0cc8f3230380f3
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 21391843477
noncomputable def c2038t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cf303ffc0cf30333c0ccc0f30cc380332cc0380cfc000c0c0fc00304c033
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2038t⟩
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  decide +kernel
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 21417443477
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e03cc0c1f307c0100c00fcfc04332
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 21420643477
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf20ccbf32ffcbffc03043fc00c00fc3ff3c32
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3cfccfff3ffffe03cfcfefcf8cfe3ff8c3f
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 22659051297
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cc303ffc0cc30333c0cc00f300cc800cd03334030c000c0000c003040033
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 22659051477
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f03fc0f333c8ff230fc3320334c32030403000f033c0f04f32
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 22662267217
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc30e0cc800e03cc0c10f040f000c03300fc00cd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 22659115217
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f33ccc3f0cfc3320ccc0cd00c00c133340f3
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 22659131257
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700100c0c0c3c33301
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3203f4c320cc80f3
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 22659131297
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f033cf303ffc0cf30333c0ccc0f300cc8c0fd033f4330c000c3300c00304c033
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 22662347217
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc10fc33f003040f000c3030ccc30f0
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c380f330fcc0e3f040fd0cc830e
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 23942243257
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0cc80ce03cc301030430c00c000c0004032
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 23942243457
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10cf0c013c043f000c033003c003c
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03380f330fc00e0f04fc10cc830e
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23945451217
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0ce0c3433203cc0c10f040f000c03300fc000d
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 23977451217
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc33e3c3433203f8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
