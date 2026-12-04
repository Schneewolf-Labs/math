import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1968M : Machine 4 := unpackMachine4 10281101597
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7ff1f3c43f13fc7c3d
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbf32fff7c320ccbcf2
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 10281109597
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc00c00f033f0ffc
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4ff133c7cf10fc7ff1
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 10281117597
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7f3df3f7ff1f3c43f13fc7c3d
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1970tll c1970tlr
noncomputable def c1970trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cfbff20ccbf32f3c8c3e
noncomputable def c1970trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c1970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1970trl c1970trr
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970trl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970trl.values = true := by
  decide +kernel
theorem c1970trr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970trr.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1970trl c1970trr (by decide +kernel) c1970trl_closed c1970trr_closed
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 11944965597
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323f0c4ff31003c4fffc000c0f0fc3f3f0f031
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0300c0f0f0cf3c303effccbf3f2fffc83c3e
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 12008965597
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cbf0323fcc4fc3103cc400f1000c40ffc3fff0f0fc000c000fc3f3f0f031
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03f0c0c0300f0c0f0f0c0f83ff2fffc833f2ff0cbff32fcfc83c3e
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 12648965597
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323f0c4ff31003c4fffc000c0f0fc3f3f0f031
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf030cc0f0f0cf3c303effccbf3f2fffc83c3e
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 14120965597
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3e0ffcffff0c40f100c0cfcf3f3c32
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 15400989597
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffcc3ef0cb03e0ffcccd03c70f130c403033f3cfcf0c7ccd
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 15400997597
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fff03ff0c8c3e0ffcccd03c70f130c403033f3cfcf0c7ccd
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 15401029597
noncomputable def c1977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3100c0cfcf3f00f1
noncomputable def c1977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3e30fbc3e0cfbf3e
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tl.values = true := by
  decide +kernel
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977tr.values = true := by
  decide +kernel
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 15401037597
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3100c0cfcf3f00f1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3f30fbc3e0cfff3f
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 15401053597
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c3230fbcff
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 15401061597
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ef3f7c320ffc0f1f0f7cfc00c0cfcf0c4cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 15401069597
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 15401077597
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ff0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 15401101597
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfcf3f00f1
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ff83ff3ffcc3e3ff7ffdf0c8cfe
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 15401109597
noncomputable def c1984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ff8c3e0ffbffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1984t⟩
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  decide +kernel
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 15401117597
noncomputable def c1985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c3e0ffc0f133f7cfc00c0cfcf0c7cfd
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  decide +kernel
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 16680973597
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7cfc00c303033f3c31
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfef0c8c3ef0fbcfe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 16680989597
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdc3c4c0df037cfcf0c7cf000c0cf033f00f1
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3f83ffcffc0fec3fbc32ff3703230f8cfe
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 16681013597
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f1f034cfc00c0c3cf0f3cfc
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 16681029597
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff0c80f1f037cfc00c0cfcf0c4c3e
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 16681037597
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccfef3fbc3ff0c80f1f037cfc00c0cfcf0c4c3e
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 16681053597
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe30fbc3e33f8cff
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 16681061597
noncomputable def c1992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1992t⟩
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  decide +kernel
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 16681069597
noncomputable def c1993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  decide +kernel
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 16681093597
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 16681101597
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0c40f100c0cfcf3f03f1
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfefff7c3230f8ffe
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 16681109597
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe30f8cfe0ffc0f1f0f7cfc00c0cfcf0c7c32
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 16681117597
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fcc3ef0f7c32f0c403033f3cfc03c7c3e
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 18024965597
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cf1f3c7cfc00c303033f3c31
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fbc03f0ffcff
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 18344965597
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c40f1f0c8cfc00c0c3cf0f3cfc
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 1) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 18472965597
noncomputable def c2000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff30f80f1f0cbcfc00c0cfcf0c7c3e
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2000t⟩
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  decide +kernel
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 18728965597
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 18792965597
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 18984965597
noncomputable def c2003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  decide +kernel
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 20584965597
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff0320c0f80fc303ff0f031000c0f0fc00ff000f1
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 20968965597
noncomputable def c2005t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c33ff0cfc83ff20c0f80f31003c40ffc000c0f0fc3c0c7f032
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2005t⟩
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  decide +kernel
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 21096965597
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8fc313fcc400f103ff0fffc000c0f0fc3f3f0f031
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0f0303f0c33ff0f0f80003fcfcbfff20c0f80c03
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 2) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 21416965597
noncomputable def c2007t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc303e03fcc33ff3c0c400f1000c0f0fc03ff3f032
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2007t⟩
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 2) c2007t.values = true := by
  decide +kernel
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 21736965597
noncomputable def c2008t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fffc0c8303e03fccf031000c0f0fc03ff000f1
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2008t⟩
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  decide +kernel
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 21800989597
noncomputable def c2009tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c2009tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf334c0dcfc4ff1ffc7c0d
noncomputable def c2009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2009tll c2009tlr
noncomputable def c2009trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30f80fec3fbc323f37fcdc0cb03e
noncomputable def c2009trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffffe0ffb3fe3ff83ff
noncomputable def c2009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2009trl c2009trr
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tll_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tll.values = true := by
  decide +kernel
theorem c2009tlr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tlr.values = true := by
  decide +kernel
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2009tll c2009tlr (by decide +kernel) c2009tll_closed c2009tlr_closed
theorem c2009trl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trl.values = true := by
  decide +kernel
theorem c2009trr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009trr.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2009trl c2009trr (by decide +kernel) c2009trl_closed c2009trr_closed
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 21800997597
noncomputable def c2010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd3c337f0cd3ffc40ff10ffc7fff13c3c7f031003c7f0fc000c0f0fc3c0c7f0f1
noncomputable def c2010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff30fffc03f00fffc3ff3cffbf03e0cffbf0323ff37ffcd0c0fbf3fe
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2010t⟩
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tl.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010tr.values = true := by
  decide +kernel
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 2) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 21801029597
noncomputable def c2011tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c2011tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf37f0df337ff1f3c43f13fc7c0d
noncomputable def c2011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2011tll c2011tlr
noncomputable def c2011trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbf32ff37c320ccbcf2
noncomputable def c2011trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffefcf8cfef3fbffe
noncomputable def c2011tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2011trl c2011trr
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2011t⟩
theorem c2011tll_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tll.values = true := by
  decide +kernel
theorem c2011tlr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tlr.values = true := by
  decide +kernel
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2011tll c2011tlr (by decide +kernel) c2011tll_closed c2011tlr_closed
theorem c2011trl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trl.values = true := by
  decide +kernel
theorem c2011trr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011trr.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2011trl c2011trr (by decide +kernel) c2011trl_closed c2011trr_closed
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 21801053597
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f10fc7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3e33fbffd0ff4ffdf0c8ffe
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 21801061597
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfcf3f00f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ff83ff3ffcc3e3ff7ffdf0c8cfe
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 21801069597
noncomputable def c2014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3df3f43fdf0c40f100c0cfcf3f03f1
noncomputable def c2014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c8c3ef0f8ffe
noncomputable def c2014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2014tl c2014tr
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2014t⟩
theorem c2014tl_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tl.values = true := by
  decide +kernel
theorem c2014tr_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014tr.values = true := by
  decide +kernel
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2014tl c2014tr (by decide +kernel) c2014tl_closed c2014tr_closed
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 21801077597
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff0320c0f800f1000c0f0fc3c0c40ffd
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 21801093597
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc433fc000c00ff03c3f03ffc
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe0cffc303e03ff4fffdfc0c833fe
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 2) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 21801101597
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfcf3f00f1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ff83ff3ffcc3e3ff7ffdf0c8cfe
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 21801109597
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f7c3103c4cfc00c03f0f3f03f1
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfef0c83f230f83fe
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 23080989597
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd0c037300d00f34f031003c730f0000c030f03c3f300f1
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff33ff03ffb0ffe33ff800fec03fbf032ccf34c0320c0f8c0fe
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 2) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 23081029597
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdffc43f13fc7c0d33c7c3103c4cfc00c03f0f3f3cf1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ffbcfe0ffbffefcf833e3cf8c3ef0c83f2f0f8cfe
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 23081037597
noncomputable def c2021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c31fcc40f1f3f0ffc00c03f033f3ffc
noncomputable def c2021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8fcdff37c32fc34ccd3037c0d3c37ccd
noncomputable def c2021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2021tll c2021tlr
noncomputable def c2021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ffbf3e03f8cfe30fbc3ef3c83f2ffc8f3e
noncomputable def c2021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33ffff803f30fcf3f
noncomputable def c2021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2021trl c2021trr
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2021t⟩
theorem c2021tll_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tll.values = true := by
  decide +kernel
theorem c2021tlr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tlr.values = true := by
  decide +kernel
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2021tll c2021tlr (by decide +kernel) c2021tll_closed c2021tlr_closed
theorem c2021trl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trl.values = true := by
  decide +kernel
theorem c2021trr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021trr.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2021trl c2021trr (by decide +kernel) c2021trl_closed c2021trr_closed
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 23081053597
noncomputable def c2022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f4cfcf3f03f000c3c30f0f3ffc
noncomputable def c2022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffff8cff0ffccfe0ff83f2fff7c3230f8ffe
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  decide +kernel
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 23081061597
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfdf3f3c3100c03f033f00f1
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33f83fef0c83f230f8ffe
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 23081069597
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3103c4cfc00c03f0f3f03f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe0fc8c3ef0f83fe
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 23081101597
noncomputable def c2025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff43f1f0f4cfdf3f3c3100c03f033f00f1
noncomputable def c2025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfefff7c320fc83fe
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2025t⟩
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tl.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025tr.values = true := by
  decide +kernel
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 23081109597
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfdf3f3c3100c03f033f00f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfef0c83f230f83fe
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 1) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 23081117597
noncomputable def c2027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3103c4cfc00c03f0f3f03f1
noncomputable def c2027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0ff8ffe0fc8c3e33fbffe
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2027t⟩
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tl.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027tr.values = true := by
  decide +kernel
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 24808965597
noncomputable def c2028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30f8cf23fc83c303c7c310cc7cfc00c0cfc0ff3c32
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2028t⟩
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  decide +kernel
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 1065133297
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3c300c00c303003c3c31
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00ccc3ef0f8cfe3337ccd3fc7ff1f037c32
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 1193133297
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1f0c40f100c3030c0330f1
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00ccc3ef0f8cfef0c80f2f034ccdf3370f2
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 20521157217
noncomputable def c2031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf340fcd3c33400f103fc433cd3ffc00ff00ffc033f0000c0f0f03cfc0f031
noncomputable def c2031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e3ff37f0320cffbc0ff
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2031t⟩
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  decide +kernel
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 23081157217
noncomputable def c2032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc8f3f2fc0c83fcd3ff34f0f23cf34f0cd0cf3400f1000c0f03103fc40fcd
noncomputable def c2032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc3ffef00fc303e0ffc8fff20cffbc0ff
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2032t⟩
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tl.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tr.values = true := by
  decide +kernel
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 105173297
noncomputable def c2033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30c003030fc323337ccd30f80f1fc33c31cc30030003030c3c330f1
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  decide +kernel
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 745173297
noncomputable def c2034tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030c0c030f330fccc3300c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4f0f1fc3c70cf1003c4f031fc0c4f30c0cc33330cfcc3300f1
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2034tll c2034tlr
noncomputable def c2034trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323f337fccd0f334cccdf33373ccd03334f0cdfc334c0cd3f3c7fcf1f03370ccd
noncomputable def c2034trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003cff33e300cf333efc0f8333e3ccfb00f3
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2034t⟩
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tll.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tlr.values = true := by
  decide +kernel
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034trl.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034trr.values = true := by
  decide +kernel
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 2) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 1321173397
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c43cf13c3c7f031003c7f0f1fcc30330c3cc30c330000c00330f0cc0f031
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3ccfbf33e0f03c303efc0fbf0cdff3c4f0cdfc0c8333e
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 2) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 3881173397
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c4f0cd0f3c7f0f1033c4fcf1003c4f031fc0c4f30c000c0330cfcc30f0f1
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3ccfbf33e0f03c303efc0f8c332fc0c80332f0cc8333e
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 7721173397
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf34ff31003c4f0cd3c0c4fc31000c0330c0fc30f331
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e0303ff3f2fffc8303effccbf0f2fc0cbfc32fcccbfcf2
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 2) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 10281173397
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf34ffcd003c4f0cd3f334fc313ccc43f0c000c0330c3c0c4ff31
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e0303ff3f2fffc8303effccbf0f2fc0cbfc32fcccbfcf2
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 14121173397
noncomputable def c2039tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e03b1740a9780ec5d02a6203b2930a98d976a248a6365da89229880eca4c8a62c5da890002b176a242a62c5da8900005976180000000006000003176180000a03b2890002d976a24
noncomputable def c2039tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x131980076154c52001e2c40002ec32814c660000a0400000032810152001d854a97d9765d08a5f65d9742297b1765d0001ec5d9740a97b1765d0001f65d97400548000281
noncomputable def c2039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377131148752) c2039tll c2039tlr
noncomputable def c2039trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048e000ac5d9238a9280003820152bb2e365314aecb8d98cca0000e09314aecbb3d0152762e3640002ecbb3d0152762ecf53149d8bb3d0152bb2ecf53149d8b8d9
noncomputable def c2039trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54aed47c74c52bb51f1c0549d947c700007651e5c0002ed47974c527651f1e298b1764ae2a6365d92ba29880ec4ae8a620002678a9880ec4ae2a62c5d92ba298d9764ae
noncomputable def c2039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764896398) c2039trl c2039trr
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30980925) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x165d98bb00ec5d96762c0038000), (unpackWindows 7 3 5 0x98ce29895314c5202a40028000), c2039t⟩
theorem c2039tll_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tll.values = true := by
  decide +kernel
theorem c2039tlr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tlr.values = true := by
  decide +kernel
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377131148752) c2039tll c2039tlr (by decide +kernel) c2039tll_closed c2039tlr_closed
theorem c2039trl_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trl.values = true := by
  decide +kernel
theorem c2039trr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039trr.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764896398) c2039trl c2039trr (by decide +kernel) c2039trl_closed c2039trr_closed
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 2) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30980925) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 16681173397
noncomputable def c2040tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb0ca0671980002810000000ca06338d976a4c8ce2c5da930a98d976a4c01520000a0633880eca4c000b65da890a9880eca4c000a03b289000000001800000c5d86000005976180000ac5da890a98b176a4c
noncomputable def c2040tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27199d8b8d90152762e3653199d8b8d94c66bb2ecf40002ecbb3d0152bb2ecf6719aecbb3d4c66762ecf40001d8bb3d0152762ecf531980078b14c66001d85671980076159c66001e2c67199d8bb3d
noncomputable def c2040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682826261) c2040tll c2040tlr
noncomputable def c2040trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x780ec5d22a6365da6ba338d9769ae2a62c5da6b8a9880ec9ae8ce203b26ba338b1769ae000b65d9238002800048e000ac5d9238a9280003824c66bb2e366719aecb8d98cca0000e0a338800099e
noncomputable def c2040trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2719aed47c70152bb51f1d319aed47c74c667651f1c0002ed479701527651f1e7199d947c78cdf65d9748007d9765d22a5f65d9748a97b1765d28cde03b1748007b1765d28cdec5d97480001d94797
noncomputable def c2040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727863707090) c2040trl c2040trr
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22731864281) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x165d98bb00ec5d96762c0038000), (unpackWindows 7 3 5 0x138cd319c6712a6202a40028000), c2040t⟩
theorem c2040tll_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tll.values = true := by
  decide +kernel
theorem c2040tlr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tlr.values = true := by
  decide +kernel
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682826261) c2040tll c2040tlr (by decide +kernel) c2040tll_closed c2040tlr_closed
theorem c2040trl_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trl.values = true := by
  decide +kernel
theorem c2040trr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040trr.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727863707090) c2040trl c2040trr (by decide +kernel) c2040trl_closed c2040trr_closed
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 2) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22731864281) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 20521173397
noncomputable def c2041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c43f0c3c0c43c0c000c000f00c030330c
noncomputable def c2041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334f30d3fc34f00d3fcc400f100fc4fc0d
noncomputable def c2041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2041tll c2041tlr
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3cfe000fc3c3efffc8303e0c3fbfcf2ffccbf0f2ff0c8f3cd3ff37f032fcccbf3f2
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2041t⟩
theorem c2041tll_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tll.values = true := by
  decide +kernel
theorem c2041tlr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tlr.values = true := by
  decide +kernel
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2041tll c2041tlr (by decide +kernel) c2041tll_closed c2041tlr_closed
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 2) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 21801173397
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf34ff31003c4f0cd3c0c4fc31000c0330c0fc30f331
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3e030fff3f2fffc8303effccbf0f2fc0cbfc32fcccbfcf2
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 23081173397
noncomputable def c2043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c4330c000c0300c0f0303f0c
noncomputable def c2043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334ff0d3c334fc0d003c403f13c034f30d
noncomputable def c2043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2043tll c2043tlr
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3cfe000fc3c3efffc8303e0c3fbfcf2003cbf0f2fccc8ffcdfc0cbfc32ffccbf3f2
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2043t⟩
theorem c2043tll_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tll.values = true := by
  decide +kernel
theorem c2043tlr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tlr.values = true := by
  decide +kernel
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2043tll c2043tlr (by decide +kernel) c2043tll_closed c2043tlr_closed
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 105173497
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f3cf0c40f10cf333c00c3030c0f0f3c
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f0f8c03330fc32f3c4ccdf334c3e
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 745173497
noncomputable def c2045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f0c8ccdf334c3ef0c4f3cfcf3c3c00c3c300cf00f1
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  decide +kernel
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 2601173597
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f334030d3fcc400f103c34f0313f0c4333c000c00c300fcf0f331
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f80ccffcfcbfff20c0fbff32fc3cbfc323ff37f032fcccbfcf2
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 3881173597
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc337f032cc3c700f10c3c4f0cdfc0c7f33c3c0c7333c000c0333c3ccf000f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc33e0333f033e3c0f8033e30cfb0ccf
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 7721173597
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbae203b2b32ebbb2aeaac2a6eeabaab2ebbbaaeaac000a03b2a90002baaeaa40000000060000032ae1800000eab8600a9bb2aeaac
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd67656ee577580078b101527656ee53759d95bb90152001d85571980076155c660000a0400000032810001570ca0537580078b1
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaee03b1758002baae48ebae20002678a9b80ec5d68cca0000e08002800048e4dd75756ee5775d5d5bb92a4a0000e08002b2ae48e
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dd75755d7d7759d9574701535755d7d375d5d575f00007655c5c00055d5717baeecab9758a9bbaae5d6baeeeab97593759d95747
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728989623766) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22772800441) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15754ecabaae655c03b00038000), (unpackWindows 9 3 5 0x5d772a6eb8ceeb8aeeb4dd602a40028000), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728989623766) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22772800441) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 10281173597
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c7fcf1033c4f0f1fc3c43cf1003c4f031fc0c4f33c000c0333cfccf030f1
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cf33efccf83ccf00cf8f03efc0f80332fc337f0320c0f8333e
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 14121173597
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fff0320c0f800f1000c0333c3c0c4f0cd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 16681173597
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f13c3c7f0f1fccf0f031000c0333c3ccf3f031
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33efc0c8303efc0fbf33e
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 2) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 20521173597
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff80cff3f337f0320c0f800f103fc4333c000c003f03c0c4f0cd
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 2) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 21801173597
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c334f30d3fc34f00d003c403f13f034f3313c0c4fc310ccf000300c0f03c3c0fcf0ff31
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3cfe003fc3c3efffc8303e0c3fbfcf2ffccbf0f2ff0c8f3cd3ff37f032fcccbf3f2
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 2) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 23081173597
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff80cfffc0c803f20c0f80ff13c334f031000c0333c003c4fccd
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 1321197217
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c0df3c43f13fc7c3103c40f000c3030c3c0cf1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff0f8cfef337c3230fbcfe
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 2601197217
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f30f830fcc3cccdf3340f100c3c31c3c7c32
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 3881197217
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337032ffc7c0d3337cf10fc40f100c3c3133c4ff1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff0f8cfe03cb0f230fbcfe
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 5545197217
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f10cc0f3000c0c30f0c3f30
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323f37fcdf0c8ccdf037f0d0337ccd
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fbffec00cf3effc8c3ef0fbf3e
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3f3c3030f0c30f0cc0f
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 6185197217
noncomputable def c2059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7ff0f0c7f31f3c03f000c00f033c0ff0
noncomputable def c2059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8fcdff37c323337ccdffc7c0dfc343cd
noncomputable def c2059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2059tll c2059tlr
noncomputable def c2059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfe3ffbffe3cfbf3effc8c3ef0f8cfe
noncomputable def c2059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0fcf3f3cccc0f3c3ccc0f
noncomputable def c2059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2059trl c2059trr
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059tll_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tll.values = true := by
  decide +kernel
theorem c2059tlr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tlr.values = true := by
  decide +kernel
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2059tll c2059tlr (by decide +kernel) c2059tll_closed c2059tlr_closed
theorem c2059trl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059trl.values = true := by
  decide +kernel
theorem c2059trr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059trr.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2059trl c2059trr (by decide +kernel) c2059trl_closed c2059trr_closed
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 7721197237
noncomputable def c2060tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4c0cf03333000c30300cc000c
noncomputable def c2060tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337f0d3337ff103c4cf1f3c7c0d
noncomputable def c2060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2060tll c2060tlr
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0ff3fbffef03cf3e30fbc3ef3cbfcdf0cbf32ffcbf3e
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060tll_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tll.values = true := by
  decide +kernel
theorem c2060tlr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tlr.values = true := by
  decide +kernel
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2060tll c2060tlr (by decide +kernel) c2060tll_closed c2060tlr_closed
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 7721197277
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7c0c00c000c3033c31
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff34ccdffc7c0dfc37ccd
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf32f0c8332cccbcf2
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ffcfbcfefffbc0f
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 7721197337
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc37ff1f034ccd03c7c31fcc4c0c00c000cf033cf1
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03fffe303c30ffcfbc3e3cfbff2fccbcf230fbcfe
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 7721197377
noncomputable def c2063tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7c0c00c000c3030c31
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f37f0df3c7ff1f034ccd
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2063tll c2063tlr
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0ff3fbffef03cf3e30fbc3effcbc32fccbcf200fbf3e
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tll.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tlr.values = true := by
  decide +kernel
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 7721197457
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337c0df3c7ff1fc37f31f0c4f31f0f003000f0c3c30c40f1
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303fcfefffbc0f3cf8c3ef0fbcf2f0cbf32ffcbf3e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 7721197537
noncomputable def c2065tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc00f0c3c00c00f00fc3c3c
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0fc7ff1f0340f1fff3c31fcc7cf1
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2065tll c2065tlr
noncomputable def c2065trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c2065trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffe33fbcfe3ff8c0f
noncomputable def c2065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2065trl c2065trr
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2065t⟩
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tll.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tlr.values = true := by
  decide +kernel
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065trl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065trl.values = true := by
  decide +kernel
theorem c2065trr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065trr.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2065trl c2065trr (by decide +kernel) c2065trl_closed c2065trr_closed
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 7721197557
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cd3ff3400f13c334fccd3f0c4f331000c00c3c3c0c4ff31
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3ffff20c0f83c3efc3cbfcf2ff0cbf332ffccbf3f2
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 2) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 7721197577
noncomputable def c2067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7c3c00c003c30f3c31
noncomputable def c2067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f334fcdff37f0d3037c0d3c34ccd
noncomputable def c2067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2067tll c2067tlr
noncomputable def c2067trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3e03cbcf2ffcbc3e
noncomputable def c2067trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f3ffbffe003fc0f
noncomputable def c2067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2067trl c2067trr
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tll_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tll.values = true := by
  decide +kernel
theorem c2067tlr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tlr.values = true := by
  decide +kernel
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2067tll c2067tlr (by decide +kernel) c2067tll_closed c2067tlr_closed
theorem c2067trl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067trl.values = true := by
  decide +kernel
theorem c2067trr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067trr.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2067trl c2067trr (by decide +kernel) c2067trl_closed c2067trr_closed
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 9385197217
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3c7ff10037f3100c0031f0c40f1
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbccdfc340cd3334fcd
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2068tll c2068tlr
noncomputable def c2068trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8f3efcf8c3efccbcf2ffcbc3e
noncomputable def c2068trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c2068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2068trl c2068trr
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068trl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068trl.values = true := by
  decide +kernel
theorem c2068trr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068trr.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2068trl c2068trr (by decide +kernel) c2068trl_closed c2068trr_closed
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 10025197217
noncomputable def c2069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf10fc7ff1f0c7f3100c00f000c40f1
noncomputable def c2069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f37fcd30c8ccdf037f0d0337ccd
noncomputable def c2069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2069tll c2069tlr
noncomputable def c2069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3efccbcf2ffcbc3e
noncomputable def c2069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80330cccc0f
noncomputable def c2069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2069trl c2069trr
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069tll_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tll.values = true := by
  decide +kernel
theorem c2069tlr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tlr.values = true := by
  decide +kernel
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2069tll c2069tlr (by decide +kernel) c2069tll_closed c2069tlr_closed
theorem c2069trl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069trl.values = true := by
  decide +kernel
theorem c2069trr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069trr.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2069trl c2069trr (by decide +kernel) c2069trl_closed c2069trr_closed
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 10281197217
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323f37fcd3337c0dfc37ccdf3c7f3103c7c3100c0c313cc7ff1
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303fcfefffbc0f3cf8c3ef0fbff2fccbcf200fbf3e
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 11945197217
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf323f34ccdf337fcdf037cf1ffc7f3100c3c3103c7f0d
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30ffffbf3ef3fbc3effc8c3e3cf8003
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 12585197217
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbfcdf0cbccdfc34ccd3f37ff1f3c43f1fcc403003c3c3103c7c0d
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f00cc00ff03cffe33fbcfe3cfbff230fbc3efcfbffe
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
