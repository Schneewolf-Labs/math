import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2053M : Machine 4 := unpackMachine4 549577477
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c13ff3ffc0f07c3c33f3c3000c0c3030f3cfc
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0303fbcfe0ff803e30fbffd0ff4ffdf0cbc3e
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 741577477
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f3c3000c0c3030f3cfc
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3303fbcfe0ffbc3200f8ffdf3f43fdfff7c3e
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 805577477
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe30cfc3203f70fdc0c803e
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 869577477
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3200f80fe03043c100c0c3030f00fd
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 933577477
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3200f80fe03043c100c0c3030f00fd
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 1061577477
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f3c3000c0c3030f3cfc
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3303fbcfe0ffbc3200f8ffdf3f43fdfff7c3e
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 1125577477
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0307c3c33f3c3000c0c3030f3cfc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3303fbcfe0ffbc3200f8ffdf3f43fdfff7c3e
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 1189577477
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef0c803e33f80c10f04c3c00c0c30f0f00fd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 8998377477
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf43c10cf4f3d3ff3ffcfcf0cfcf3f00c1
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf32f3cbff23ff7ffd33f7cfd0ff7c32
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff3f83fe0cfbf3e03fbffe
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 10278377477
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f40c10f04ffc33f3cfcfff0c3c3fc3ff033c003030c3c30f3c3c3c
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fffe333fcfefcf80fe0ff833e00fbc3efff7cfd0ff4ffdf0c8f3e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 23078377477
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f40c13ff3ffc0f07c3c33f3c3000c0c3030f3cfc
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3f83fefff803ef0fbffd0ff4ffdf0c80fe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 99337497
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f304c3c00c303030c00c1
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f80fec3fb0fd3f07fc103f403e
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 163497497
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030f00c1
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8002ff040fdc3f403e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 163657497
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3001
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8002ff040fdc3f403e
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 163817497
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030f00c1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8002ff040fdc3f403e
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 163977497
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3001
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303fb0fe000c002ff040fdc3f403e
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 164297497
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070c13307cc130f300100c303030c00c1
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03e03fb0fec3f40023f07fc103f403e
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 164457497
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3001
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8002ff040fdc3f403e
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 164777497
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1000700100c0c3030f00c1
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f8003c00c03e03f70fd00080fe
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 165097497
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030f00c1
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8032ff040fdc3f403e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 165257497
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0700100c0c3030f0c01
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f80fec3f8032ff040fdc3f7032
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 165417497
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030f00c1
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f80fec3f8c3203f70fd00cbc32
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 165577497
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0700100c0c3030f00c1
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0fe300c03e03f70fd00c80fe
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 165897497
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c3c
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f80fec3fb0fd3f07fc103f4032
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 166057497
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0700100c0c3030f00c1
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8032ff040fdc3f403e
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 166377497
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c0040c100c0c3030f30c1
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3c3fbc03030c03e03f70fd00c80fe
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 227497497
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c0fec3fb00203f70fd00f8fc10f073c1030403030c0c3cc307fc1
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 227657497
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf0400100c0c3030f00c1
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fb00203f70fd000803e
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 227817497
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030f30c1
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fb00203f70fd000803e
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 227977497
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0fe000c03ec3f4002c0080fe
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 228457497
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc0303f700200fbc010304c3c00c0c3030043c1
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 228777497
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f00200f80fe03043c100c0c3030f00fd
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 229097497
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c0fec3fb03203f70fd00f8fc10f073c1030403030c0c3cc307fc1
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 229257497
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c0c3030f00c1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fb032ff040fdc3f403e
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 229417497
noncomputable def c2087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbc32c3f703230c803e
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  decide +kernel
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 229577497
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030f30c1
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0fe300c03e03f70fdc0c80fe
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 230057497
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c13307cc10f040c100c0c3030f30c1
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f80fec3fb032ff040fdc3f403e
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 230377497
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c3fbc03330f03ec3f703200f80fe
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 291337497
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c3030f30c1
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00c0fe03f70fd00fb0fe
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 419337497
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f403e03f80c100c0c3030f03c1
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 483337497
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd00f80fe03043c100c0c3030f0c3d
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 9571337497
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303c0fd00f80fe03043c100c0c3030f003d
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 10851337497
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03fbc0303043c100c0c3030f00fd
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 23651337497
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03fbc0303043c100c0c3030f00fd
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 3299337497
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20003cb5042a01ede9670a807b7a5000001e60440000003201acec00016361548003d9d042a01ee6f010a800048c9c2a0001230046800018000000000602a9380001809f2a000060270a807b9bc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85520000e0e1598003b6f00203dbeb980080003ae6ace0000eb9ab380f6fae600080001a3a159800be59856601e61c40080f6fcd58567b7e6106b3e0003cd5ace03dbf356b3e0000aae
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115316801) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63dbc0018000), (unpackWindows 9 3 5 0x567c9c2a0856159d67000210aa40020000), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115316801) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 4579337497
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8000eeb62e980796a58ea601e5a975348003c9d000001ddc45d348003c9d03a601e5a962e980798b48ea600012300e980798b48d16000060000000001809a4e0000600045800018003a600012300000003201
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x74e2000e99dd348000383d4d20000e0c0070f2d9de001c000e77a71d00039de9c5c3cb6778002000058e74e201df545d38e5b77699c5c3cb6f3400065b773974e396ddce40070f2dbcd9c743cb6f3671a000058e
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687038929837) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cb40018000), (unpackWindows 12 3 5 0x9c7538d23a9c5d303a6e9c6717000ed4d2e9a40020000), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687038929837) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 16099337497
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f7ee1040020003db50001d7ee10410b807d7a5000001ee0461748003e9dbcf20002ab40000003201042e05fe6f010b82bf9bc042e00012300000000180ba4e00006000468000180042e01f66f2f3c800058d
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x85e600573fe1798003cf785e6002f3fc00857efbee00203ebefb80082fefbee85d20000e0c002000068e85e6002ff961798015fe50020bfbf77410b82bf7cdbcf20002b540080fafddd00215fbf7740080003bee
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71808055245) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x15f817f00fa0056bf7afef1f5e002c0018000), (unpackWindows 6 3 5 0x10bc2f300210ba40020000), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71808055245) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 17379337497
noncomputable def c2100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2359b6fb8b40000000c8063598efb8b48d6601e62d00e98efb8b403a6dbee2d00e9800048c8d66000123004580001800000000060269380001808d5600006000e980798b4
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2359b6fb6c5001c3cb6f363598efb6c50001b6ddce40e98efb6c503a6dbedb140020003bad9c6a000eeb40e980796a574d2000f276b348003c9d8d6601e5a9400065b7739
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 489233) c2100tll c2100tlr
noncomputable def c2100trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x271a80039de001c3cb677a71a800058eace3b6df754002000058e001c000e779d38e5b7dd5ace396df755d388077dd5001d7db6f3671adf6dbcdace201df755d38edb7dd5
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x74e3b6debbeb38edb7aeface201debbdd38e5b7aeface396debbdd388003ae7ace2000eb9dd348000383001d7db677a71adf6d9deacd20000e0dd388077aef
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687189047774) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687189048269) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b7d8efb00f3b6df2db8077beda3cb40018000), (unpackWindows 10 3 5 0x271ac6b303a759c5d38800eacd2e9a40020000), c2100t⟩
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tll.values = true := by
  decide +kernel
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 489233) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trl.values = true := by
  decide +kernel
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687189047774) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687189048269) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 803497497
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fb002ff040fdc3f403e
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 803657497
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3c01
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f80fec3f8002ff040fdc3f7002
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 803817497
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fb00203f70fd000803e
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 803977497
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c3030f3c01
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe00cf002ff040fdc3f403e
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 804457497
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc3303f700200fbc010304c3c00c0c3030043c1
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 804777497
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c00803e03f80c10f04c3c00c0c30f0040fd
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 805097497
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07c0100c0c3030f00c1
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fb032ff040fdc3f403e
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 805257497
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c3030f3c01
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fb032ff040fdc3f403e
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 805417497
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f80fec3f8c3203f70fdc0cbc32
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 805577497
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07c0100c0c3030f00c1
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30cc03e03f70fdc0c80fe
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 806057497
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1f0040c100c0c3030f30c1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0f80fec3fb032ff040fdc3f403e
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 867497497
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c130f00c100c303030c30c1
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0f80fec3fbc02ff040fdc3f403e
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 867657497
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c0c3030f3001
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f80fec3f8002ff040fdc3f7c02
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 867817497
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fbc02c3f4002c00803e
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 867977497
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c100c0c3030f30c1
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fec0cc03ec3f4c02f0080fe
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 868297497
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0cc0fdf00803ef0f00c100c0c3030f03c1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 869257497
noncomputable def c2117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c0c3030f3c01
noncomputable def c2117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300f80fec3fb032ff040fdc3f7c32
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  decide +kernel
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 869417497
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3200f80fe03043c100c0c3030f00fd
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 869577497
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3200f80fe03043c100c0c3030f00fd
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 870217497
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef0c803e33f80c10f04c3c00c0c30f0f00fd
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 931337497
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303f403e03f80c100c0c3030f03c1
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1187337497
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3300f80fe33f80c10f04c3c00c0c30f0f00fd
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 3811337497
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c100c0c3030f30c1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f0fef0cf03e03f70fd00f80fe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 5091337497
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f0fef0cf03ec3f403e03f8fc10f073c1030403030c0c3cc3040fd
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 10211337497
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0cf4f3d0f04ffc0304c3d3cf0ff030f0f3000c0c3033c0cfc
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccff3cfc33fccc0fe00f833e0ffbff3
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 11491337497
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c103f4ffc30f0cfc0307cf03fc3c3000c0c3033c3ff0
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0ffbc33333c33e3cf803e0ff4ffd30f80fe
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 17891337497
noncomputable def c2127tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x215eb73d9b4acef50000048c0021500f3d9b4acef500f3d9b4855fb00000180bd5fb0000018000000000001800008b00000180aceeb00000180002150000048c
noncomputable def c2127tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbd67700003cad00000000798110000400003cad8567700003cadacef5000799f400215cf73d9b4acef5cf73d9b400215000799f40000000003201
noncomputable def c2127tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3042305379654068) c2127tlll c2127tllr
noncomputable def c2127tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x101e7adcd5acef5eb73d6cd00215cf73d6cdacef5cf73d6cd0021500f3d6cdacef500f3d6cdacef500079ebd00000cf5b9841000001e7b984100215eb73d6cd
noncomputable def c2127tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8567700f3dcd585677ee7adcd5bd677ee7adcd50001000f3dcd5bd6776e7adcd5bd6771e7adcd5000106e7adcd5856776e7adcd500010ee7adcd5
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2346869426150613) c2127tlrl c2127tlrr
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2289218068157) c2127tll c2127tlr
noncomputable def c2127trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x856770000058e042af00003ced9deaf00003ced000040000058e9deb3cf5b9edd042b31e7b9edd042b300079edd9deb300079edd042b3cf5b9edd9deb31e7b9edd
noncomputable def c2127trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x106e7adae6000101e7adae6856771e7adae6bd6771e7adae68567700003ae6042af00000d9e9deaf00000d9e0001000003ae6bd67700003ae6
noncomputable def c2127trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3332031333270926) c2127trll c2127trlr
noncomputable def c2127trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9dea9000003838567700f3dae6bd67700f3dae6042a900000383bd677ee7adae6bd6776e7adae600010ee7adae685677ee7adae60001000f3dae6
noncomputable def c2127trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9deb31e7b9bf7042b3cf5b9bf79deb3cf5b9bf7042b31e7b9bf7042b300079bf7acef5000077a7042b300003be79deb300003be79deb300079bf7
noncomputable def c2127trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2289217599399) c2127trrl c2127trrr
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2346870768327398) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3332031349251285) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0xcf73deb73d00f3d1e7b9cf5b900079ee7ad6e7ad1e7ad0000300000), (unpackWindows 11 4 5 0xbd67785677acef5002159deb3042b3000109deaf042af0000400000), c2127t⟩
theorem c2127tlll_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tlll.values = true := by
  decide +kernel
theorem c2127tllr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tllr.values = true := by
  decide +kernel
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3042305379654068) c2127tlll c2127tllr (by decide +kernel) c2127tlll_closed c2127tllr_closed
theorem c2127tlrl_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tlrl.values = true := by
  decide +kernel
theorem c2127tlrr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tlrr.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2346869426150613) c2127tlrl c2127tlrr (by decide +kernel) c2127tlrl_closed c2127tlrr_closed
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2289218068157) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trll_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trll.values = true := by
  decide +kernel
theorem c2127trlr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trlr.values = true := by
  decide +kernel
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3332031333270926) c2127trll c2127trlr (by decide +kernel) c2127trll_closed c2127trlr_closed
theorem c2127trrl_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trrl.values = true := by
  decide +kernel
theorem c2127trrr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trrr.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2289217599399) c2127trrl c2127trrr (by decide +kernel) c2127trrl_closed c2127trrr_closed
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2346870768327398) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 3) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3332031349251285) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 24291337497
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80c10f040fdf0f0cfc00c0c3030f3cfc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 8997577597
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033c03e03f40f203f80c10f04c3c00c0c300c0403d
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 11683337597
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03f830303043c100c0c3030f00fd
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 12323337597
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c100c0c3030f0cc1
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3333ccff3303fb0fec3f403ec0f8333
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 1315505297
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c200f80c100c0c3003300fd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 2595505297
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0803e00040c100c0c3003300fd
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 3875505297
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00083c200f80c100c0c3003300fd
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 7715505297
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c200f80c100c0c3003300fd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 8995505297
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0803e00040c100c0c3003300fd
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 10275505297
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00083c200f80c100c0c3003300fd
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 14115505297
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200f80c100c0c3003300fd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 15395505297
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0803e0f0b0fdc00b3c2c304c0103040cc00c0c30c3300fd
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 16675505297
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040cc00c303030c30cc
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03ec0fb3c2c3f4c020f08fc2
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 21795505297
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c200f80c100c0c3003300fd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 163505397
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3c200f80c100c0c3003300fd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 227505397
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30303083c200f80c103f400c00c0c300330002
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 419505397
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030f080fd0ff403e0f30ff00330f3000c0c3033c00c1
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 547505397
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c03e0cf800203f43fd0f083cc3fc00cc3cc003030c033033c00c1
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 803505397
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdc3300c100c0c3003330c1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc03ecf08fc2ff0b03e
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 867505397
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdf00bcc1c304cc103f40ccc330c3000c3030c0300c1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccffc200fb3c2f3083c23f0b03e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1123505397
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83330f080fd0ff403e0f30ff00330f3000c0c3033c00c1
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 1315505497
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03ec0fb3c2c3f43c23f08cc103070c103f0030c0c0c30c3f00fd
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 2595505497
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3f0803e0f0b0fd000b3c2c30700103040fc00c0c30c3f00fd
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 3875505497
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c0fcf0b0020f08fc203f40c1c3040fc00c0c30c3f30fd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 10275505497
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c200f80c100c0c3003f00fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 14115505497
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7cfc03040fc00c0c30f0c0cfc
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fef3f43c200f8ffe
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 15395505497
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fffc200fb3c2c0083c23f080fd03070c1c3f003030c00fcf0070fd
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 16675505497
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c133040fc00c303030c30fc
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff0803ec0fb3c2c3f7c020f08fc2
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 20515505497
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200f80c100c0c3003f00fd
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 21795505497
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200f80c100c0c3003f00fd
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 419505597
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c300f833e0ff40c103f43c203f0cf03fc033000c0c303cc03fc
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 483505597
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c3c203f40c200f83fc0c0403c00c0c3003f00c1
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 99825297
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00300fb3c23f080fec3f70c103f4c0c00c0c3003043c2
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 163825297
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00c0fec3f8fc20f0b3c200fb0fdc3040fd000403030c0c0c0304002
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 227825297
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0fe3f083c2cf0803ec3f70c103f4c0c00c0c300304002
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 291825297
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3f800300fb3c23f080fec3f70c103f4c0c00c0c3003043c2
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 419825297
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030f0803e03f80c100c0c3030300fd
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 483825297
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3030300c1
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc2c0083c2cf0803e
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 547825297
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030330c1
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3f8fc230083c2cf0803e
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 739825297
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb03300fb3c23f080fec3f70c103f4c0c00c0c3003043c2
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 803825297
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3030300c1
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8fc2c0083c2cf0803e
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 867825297
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030330c1
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f8fc230083c2cf0803e
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 931825297
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080fdc3f40c100c0c3030330c1
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc0fe3f0bfc200fb0fe
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1123825297
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803ecf08fc2c0fb0fd33040fd030403030c0c0cc3043c2
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1187825297
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803ecf08fc2c0f8cc203f70fd030403030c0c0cc3043c2
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 99825497
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f304c3c00c303030c00c1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0f80fec3fbfc20f0b3c23f0803e
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 163825497
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f700100c0c3030f00c1
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbfc20f0b3c23f0803e
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 227825497
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c3030f30c1
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbfc20f0b3c23f0803e
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 291825497
noncomputable def c2176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080fdc3f40c100c0c3030f30c1
noncomputable def c2176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00c0fe3f0bfc200fb0fe
noncomputable def c2176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2176tl c2176tr
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2176t⟩
theorem c2176tl_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tl.values = true := by
  decide +kernel
theorem c2176tr_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176tr.values = true := by
  decide +kernel
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2176tl c2176tr (by decide +kernel) c2176tl_closed c2176tr_closed
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 419825497
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f0803e03f80c100c0c3030f00fd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 483825497
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3c200f80fe0304c3d00c0c3030f00fd
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 803825497
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f7c0100c0c3030f00c1
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fbfc20f0b3c23f0803e
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 867825497
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c3030f30c1
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3fbfc20f0b3c23f0803e
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 931825497
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f0803e03f80c100c0c3030f00fd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 1187825497
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3300f80fe33f80c103f4c3c00c0c30f0f03c2
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 2659985217
noncomputable def c2183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2183t⟩
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  decide +kernel
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 2723985217
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2787985217
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 2851985217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 2979985217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 3043985217
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 3107985217
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 3171985217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c03d03f400100c0c300304002
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 3299985217
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc03d03f400100c0c300304002
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 3363985217
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x803d03f70fd30040c100c0c3000070c1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c033003c0cfcf08fc2030b0c20f0803e
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 3427985217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080fdc3f400203070c100c0c30000403d
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0803ec3083c2cf08033
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 3491985217
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cc3c200f8c33000803d03f400100c0c3003040c2
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 3683985217
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc03d03f400100c0c300304002
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 3747985217
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc03d03f400100c0c300304002
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 3811985217
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fd0ff40c100c0c30000403d
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f30f0803e00cc3f3
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 3875985217
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0803e030403030c00fd
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 5219985217
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8003003c0fd00c0c3003043c2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 5283985217
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f800303040fd00c0c300004002
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 5347985217
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e000c00f03f400200c0c3003043c2
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 5539985217
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8003003c0fd00c0c3003043c2
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 5859985217
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8033003c0fd00c0c3003043c2
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 5923985217
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c03ecf08fc200cf00203f70fd030403030c0c01c3043c2
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 5987985217
noncomputable def c2205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c0333f0803ec0cc3c2c3f4c02c30403030c00c103f73c2
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2205t⟩
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  decide +kernel
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 6243985217
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8033003c0fd00c0c3003043c2
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 7715985217
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 9059985217
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c0c103f400100c0c300c04002
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 9123985217
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c0c103f400100c0c300c04002
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 9187985217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c0c103f400100c0c300c04002
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 9379985217
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c2000c0c103f400100c0c300c04002
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 9699985217
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc0c103f400100c0c300c04002
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 9763985217
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3c040c1c304c010c0400100c0c30c007301
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c03e00cc00f0f0b3c2c0080c2c308fc2
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 9827985217
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f400203070c103f4301cc0400100c0c30c004f01
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033c0cc00fcf08fc2030b0c20f0803e
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 9891985217
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cc3c200f8c3300080c103f400100c0c300c040c2
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 10083985217
noncomputable def c2216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc0c103f400100c0c300c04002
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2216t⟩
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  decide +kernel
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 10403985217
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f00f80c20f08003000803d03f400100c0c300304302
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 10467985217
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e030c0fd00c0c300304302
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 10659985217
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff00304f3000c0c300cc0cf0
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c33e0c083c200f80c3
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 11171985217
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03ccc0f03f430200c0c3003043c2
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 11683985217
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0c0c0fd00c0c3003043c2
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 11747985217
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f80030c0c00203080c100c0c3003f43c2
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 11939985217
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf83c200f830303f4ff00304f3000c0c3033c03fd
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 12323985217
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c2c304cc100c0c300307cc1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3ccff33033c333ff0803ec0fb333
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 12387985217
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2f008cc2f3080fdc3f40c100c0c30c304c02
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3ccff33c03fc330ccf033ff0803e30cf333
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 12643985217
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf83c200f833303f4ff00304f3000c0c3033c03fd
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 15395985237
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc130f4c0c00c303030c00c1
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03fb0fe03fc03e0f0b3c23f0b03e
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 15395985337
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe03fc0fd0f0803e30300c100c0c300030c3d
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 15395985377
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80fe0304c3d00c0c3030300fd
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 15395985437
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0304c3c00c0c30f0c3c3c
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0ff8ffefff803e33f7cfd0f080fe
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 15395985537
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c130f00fc00c0c300fc0cfc
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f83fe03fc3c203f4cfd3ff403e
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 15395985557
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80fe0304c3d00c0c3030f00fd
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 15395985577
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80fe0304c3d00c0c3030f00fd
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 15395985597
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c200f80fe0304c3d00c0c3030f00fd
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 16675985237
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c30f0c0ccc
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0ffb3fe03fc03e0f0b3c23f08c3e
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 16675985277
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f4ccc00c0c30f0c00c1
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0ffb3fe03ff03ecf08fc200f8c3e
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 16675985337
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c333030c0030c0cf030f0c
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2237tll c2237tlr
noncomputable def c2237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe0cf8f3e0ff803e3ff43c233f7fcc03040fd0ff4c3e
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  decide +kernel
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 16675985377
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307cccf030ccc3f33cf03fc3c3000c0c3033c3ff0
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe3cf8cfe3ff803e30f8ffd33f43fd0f0833e
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 16675985437
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7cfc0307c3c00c0c30f0c0cfc
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefff8c3ef3f43c200f83fe
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 16675985477
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c103f4cfc00c0c30f0c3cfc
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbc3e0f0803e30f83fe
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 16675985537
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f3c3000c0c300fc00fc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f83fe3ff803e30f8cfd0f040fd0f080fe
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 16675985557
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ffcfff00c1f0f0cfc00c0c30f0c3cfc
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe3ff80ff00f8c3e0ff4ffd0f08cfe
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 16675985577
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff80ff0f0803e30f80c103f7c3000c0c3033f0cfd
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 16675985597
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0803e03f4cfdf3f4cfcf3f3c3000c0c30f0f00c1
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefffbcfef0f8cfe0ff80ff
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 18019985217
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c303030c30c1
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fc03ecf08fc2ff0b03e
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 18083985217
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040fdc3f700100c0c3000040c1
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fc03ecf08fc2ff08003
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 18147985217
noncomputable def c2247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3f4002c00b0c100c0c3003040fd
noncomputable def c2247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0033f0bfc200fbc03
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2247t⟩
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  decide +kernel
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 18723985217
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f7c0100c0c3030040c1
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fc03ecf08fc2ff08033
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 18787985217
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3f4c02f00b0c100c0c3003040fd
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff0333f0bfc200fbc33
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
