import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c2040M : Machine 4 := unpackMachine4 23078348977
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c4c3df3f7c0c3330cf000c3c30f3c3ccc
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3f83fefff8f3efcfbc3ef0c8c3e0cf8cfe
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 23078349037
noncomputable def c2041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0cbc3e3ff8cfd03c4c3d33f0030f0c3c3cf3f3cfd
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2041t⟩
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  decide +kernel
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 23078349057
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8c3df0f7cfc00c0cfc03c7c32
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 23078349077
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f40f130f4cfc00c3c30f3f3cfd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 23078349137
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e33f7cfd3ff7cfe
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 23078349157
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfefff7c32f0f83fe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 23078349177
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403033f0c3d
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 23081548817
noncomputable def c2047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef0f83fefff8cfdf3f40f100c3c3130f7c32
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2047t⟩
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  decide +kernel
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 23084748817
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33f8c3d00c00f1f0cbcfe
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 23087948817
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xff8cff30f403003c7c32
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23094348837
noncomputable def c2050tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c03f0cfc3ff0
noncomputable def c2050tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2050tll c2050tlr
noncomputable def c2050trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32cff4ffdfff7cfdffc4c3d33f43fd
noncomputable def c2050trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33ff3fe33fbcfe0ff8ffe
noncomputable def c2050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2050trl c2050trr
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tll_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tll.values = true := by
  decide +kernel
theorem c2050tlr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tlr.values = true := by
  decide +kernel
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2050tll c2050tlr (by decide +kernel) c2050tll_closed c2050tlr_closed
theorem c2050trl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050trl.values = true := by
  decide +kernel
theorem c2050trr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050trr.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2050trl c2050trr (by decide +kernel) c2050trl_closed c2050trr_closed
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 23094348877
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd03c43f130f4ccc0f303f000c0cf03fc0fcc
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8cff0ffb3fe3ffb0fe33fbc3ef0cb03e03fbcfe
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 23094348937
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c03f00c300f1
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fefff8cfff0fbf3efccbcf2ffcbcfe
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 23094348977
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff43f130f4f3d3330fcc00c00f00fc00f1
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcfe0ffbffef0f833efccbcf2ffcbf3e
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 23094349037
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e33f7cfd3ff7cfe
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 23094349057
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3ef3f4ffdfff7cfe
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 23094349077
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 23094349097
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c83f130f4cfd0ff0ffc00c03f033f00f1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 23094349137
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc3fefffbc3e3ff7c32f3f8c3d03c43f10ff00300fc0cfc3ff0cfd
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 23094349157
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f130f43fc00c03f033f0ffc
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfe3ff7c32f0fbcfe
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 23094349177
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe30f40f10fc4cfc00c03f03ff0cfd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 23097548817
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8cfff0fbcfe0ff8cfd3ff43f100c00f130f7c32
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 23484748817
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83f2ffc83c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 24124748817
noncomputable def c2063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 23487948817
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff20f0cf3df0c80f100c033030f7f32
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 24127948817
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe3ff4c3d33f40f100c03f00fc7c32
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 24387148837
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc320f0ccff0f300f100c000c0330c3d
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 24387148897
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ff00fc0c30f0c0fff0c80f130f40cc00c000c0f30003
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 24387148937
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83c33cf40f130f40cc00c03300f33c32
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 24387149097
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fcc3df0c83fc00c00fc03c43c3
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 24534348817
noncomputable def c2070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f3bff203383c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2070t⟩
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  decide +kernel
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 24707148817
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c3f3cbff233fcf3df0c80f100c033030f7f32
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 24835148817
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fff2030ccfffccbc320cc8c3d00c00f13cf7cf2
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 25027148837
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f330cc333300c00c000c0333ccc
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f330f7c32cfcccff
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 25027148937
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83f33cf40f130f4ccc00c030c3f33c32
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 25027149097
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3df0c8ffc00c0cfc03c43f3
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 25356748817
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001634002cde958d5f3c03eefe000000032810000f48ca0799580fbbf02c5803eefc005580fbbf0000000006000004de91808e5603eefc331600fbbf0
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabe1f77cf9caf87ddf3e4b1c80fb5ddcc7203ed7757cc80fb5dd01627ddf2c63989f77cb12c727dde2b731c9f778ad5f327dde2b79989f77cb1
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 704084141) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5880fb65e8e6203ed9780559e6fe262af803cfcf97cf0007f4ecaf8000287a2ce0000a1e5f280000e099ca0000382f7a80000e0b9ef0000a1e
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ce0007dd3e7bc001f74c00280079af2af8001f74f2be0007dd3cc58001f9b80001e6f4838e56001f9bb9958007e6e2c58001f9b800000f3797
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3957947610718) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f33cdf37a40038000), (unpackWindows 18 3 5 0x39ef2f9e8b3995f0abe2f99cc7258e7998c731016398b0b16732b8e5602ac0028000), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 704084141) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3957947610718) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 2) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 25369548817
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf4cfd3ff43f100c03f003c4c3d
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 25372748817
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf23ff4032f0c8c3d3cf40f100c03f00fc4cfd
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fff0ef33bc0e0038c0e3c3bfce
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 25375948817
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c03f003c4f3d
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf3f03fccffff383f3f03bf0ef338c3f
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 25385548817
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfd03c43f100c03f0f0c4c3d
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f3f0cbc3ef3f8cff
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 25388748817
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfd3ff43f100c03f003c4c3d
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbffe0fcfcff
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 25391948817
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff80ff33c0c8f0fe3cff8303d0cff400f1000c00ff003fc43ffd
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 25401548817
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3fffffbc3ef3f83f33ff4c3d33f40f100c03f00fc7c32
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 25404748817
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffdf0c83f100c03f003c4c3d
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 25407948817
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f33ff4c3d33f40f100c03f00fc7c32
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 25475148817
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333ffc3200c00f130f43f2
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
