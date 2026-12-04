import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c2281M : Machine 4 := unpackMachine4 18665437217
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 20521437237
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31cf30fccff330cc00c000c03303cc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcfe33fcc3ec3c7c3df0c8cfe
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 20521437337
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0c30f0cfc30c0c00c03300033c0c
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1ff33c31fcc7cf1
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2283tll c2283tlr
noncomputable def c2283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2fff7c32fccbff2
noncomputable def c2283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffe33fbcfe3ff8cff
noncomputable def c2283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2283trl c2283trr
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283trl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trl.values = true := by
  decide +kernel
theorem c2283trr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trr.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2283trl c2283trr (by decide +kernel) c2283trl_closed c2283trr_closed
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 20521437377
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7fcc00c03cc3f33c31
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbffdf0cbf3d3fc7ff1f0f7cfd
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff203cbcf20fc8c3e
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffe33fbcfe3ff8cff
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 20521437437
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0f7c313ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3fbc32f3f7ffd30f8ffe
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 20521437457
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33fbcfefff7c3230f8ffe
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 20521437477
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 20521437497
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccfef0c8c3ef3fbc3103c4ffc00c03fcfff3c3d
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 20521437537
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfef0c8c3e33f8ffe
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 20521437577
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfd0fc7c3df3f7ffcf0c43fc00c03f03ff00f1
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8cfe0fc8c3ef3fbffe
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 22185437217
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0c83fdfcf7cfd3ff7ff1f3c43f1fcc40300cc3c3103c7c3d
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcfff3fbf3e33fbc3effc8c3e3cf8ffe
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 22825437217
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd03c43f100c03f0f0c7c3d
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ff83f330f8cfef3f8cff
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 24745437217
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf2fff7f3df3f7c32ffc40f1f3c7c3100c0330fcc7c3d
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 25385437217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f7cfdfff40f100c03f0f0c43f1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f333fbcfe3ff8cff
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 1769445277
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f100cbf31ccc4f3103c4c31f0c40cc00c300cc330331
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0c3c30c03e33cbcf230f8ccf
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 1833445277
noncomputable def c2296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003233c30f031003c4c30c000c3c00c00c300f0c
noncomputable def c2296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c8ff32003c80f3200cc833323ccc83f32
noncomputable def c2296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2296tll c2296tlr
noncomputable def c2296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc30c0f8c0c3f030c0ff2c33c803f2c0fcb0ff2
noncomputable def c2296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cf0333ccfc330f0fc3c303f0fcfc3
noncomputable def c2296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c2296trl c2296trr
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xf0fc300), c2296t⟩
theorem c2296tll_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tll.values = true := by
  decide +kernel
theorem c2296tlr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tlr.values = true := by
  decide +kernel
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2296tll c2296tlr (by decide +kernel) c2296tll_closed c2296tlr_closed
theorem c2296trl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296trl.values = true := by
  decide +kernel
theorem c2296trr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296trr.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c2296trl c2296trr (by decide +kernel) c2296trl_closed c2296trr_closed
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 1897445277
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c70032fc3c43cf13f3c4f031fc0c7c330000c0c330f003000f1
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0f03cfc0fff03cf303fcc0cf33e0c0fbf03efccfbc0c3
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 1705445297
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0fbc3230f800333c40f1c3c700c00c3030f0c7cf1
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 1833445297
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c3c7f0f1f00cbf031000c3c00c3c0c400f1
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c30ff0c33c33ff33efc0f8333e3ccfb0003
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 2537445297
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e00cf0f1f0c40f1f0cb0cc0f3300c00c000c03333cc
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 1321509337
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f10c33400f10c3c4f0f1f0030f031000c0f030fc0c3f031
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c333e3ccfbf33e3c0fbf03efc337f0320c0f8033e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 1321517337
noncomputable def c2302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4c0f0f03c3c00c3c0c3f030000c0c030f00c000f0
noncomputable def c2302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d0cfc4f3f1fcfc7f0f1003c430f13c3c403f1
noncomputable def c2302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2302tll c2302tlr
noncomputable def c2302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe3c0fbf03e0c3fbf0320c334f0cdfc334303e
noncomputable def c2302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3cc3ff30f3c33c030f0c03cf00ffc03c330f
noncomputable def c2302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2302trl c2302trr
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2302t⟩
theorem c2302tll_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tll.values = true := by
  decide +kernel
theorem c2302tlr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tlr.values = true := by
  decide +kernel
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2302tll c2302tlr (by decide +kernel) c2302tll_closed c2302tlr_closed
theorem c2302trl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trl.values = true := by
  decide +kernel
theorem c2302trr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trr.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2302trl c2302trr (by decide +kernel) c2302trl_closed c2302trr_closed
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 1321589337
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff0320c0f803fe3c0c400f1000c0f030f003030fd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 1321597337
noncomputable def c2304tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ad20042ac000655d574c01530abaac12b4c2aeab001520042ac0054baaeab04ad2eabaac1696000081c00000000600a96000081c0000eabaac000042aeab0
noncomputable def c2304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0856694a9582159a5000b5756694a95d5d59a55a57575669405480002810000000ca04a96021574c5a595755d30006021574c5a580855d3000055d5281
noncomputable def c2304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727550089036) c2304tll c2304tlr
noncomputable def c2304trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5a56eab9358002c2ae4d6000a0001238002baae4d62a56eab93592b480005c12a4a0000e0805482155b9015357556e52b4d5d55b94ad208556e56958000382
noncomputable def c2304trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54c2b362f4ad30acd8bd2b4800762f0152eacd8bd2b4bab362f0152001d85c0003ab36175a570ab9358a9580104d65a56004135800042b3617
noncomputable def c2304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727395787990) c2304trl c2304trr
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551961774501) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x10ad5d500210ab9d570000), (unpackWindows 6 3 5 0x1695952b4ad202a40028000), c2304t⟩
theorem c2304tll_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tll.values = true := by
  decide +kernel
theorem c2304tlr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tlr.values = true := by
  decide +kernel
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727550089036) c2304tll c2304tlr (by decide +kernel) c2304tll_closed c2304tlr_closed
theorem c2304trl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304trl.values = true := by
  decide +kernel
theorem c2304trr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304trr.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727395787990) c2304trl c2304trr (by decide +kernel) c2304trl_closed c2304trr_closed
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551961774501) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 1705445377
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c80f1f0c7f31f3c430ccc3000c00c0330c0330cc
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf030c0cff33fc3e3cfbcf23ccbf3230fbf3e
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 1769445377
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c3203c4331fcc7cf1c33330c033300c00c000c0c33c31
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf3cf8c3ef0f8cf23ccbf32f3cbf3e
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 1833445377
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0cbcf1fcc40f100cb30cc33300c00c000c0c33c31
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf030c0cff33fc3e3cfbcf23ccbf3230fbf3e
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 1897445377
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8f3200c80f1f3c4c32f0c730cc33300c00c000c0c33f31
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf030c0cff33ff3e000fc3ef3c8c3e3cf8303
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2473445377
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf03cc3f230f83f330c80f100cb00c00c000cf0c7c32
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 1705445397
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1c030c0c00c30300033c0c
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf300fc0330fbc3e000c00f
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 1833445397
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0330fbc3ef00c0f1f0c8c3100c300cf0c403e
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 1321589437
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fdc03c4c0fd3c0c703fc30ff000f1cc3f0f03c0c3f3f030000c33030f00f003fc
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf33f3c0fcfc3f3fcfcfccff8303e0cffb33f2fc0c833f23cfc8f0cf
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 1321509537
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd3cf37f3f10cfc4f3f1fc034f031fc0c7f0f0000c0f0f0f00f000f1
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfffcf8f0fefc3f80f3e0fcf8f03efc0c8303efc0f8ff3e
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 1321517537
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03c3c0c403f030fc3c3f0f03c0f0f0000c3c030303c3f0f0
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1fc0340ff10ffc4fff10cfc4f3f1003c4f0f1fc3c7f3f1
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe3cffbf03e3c3fbf0fefcf37f032fc33433cd3cf34303e
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c3f0f3fc3fff0f3cc3ff30f3c03ff00f0cc3c0f0f
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 1321557537
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc323ff7ffd30fbc3103c7cf000c0cf0c0f03fd
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 1321589537
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff0320c0f80ffe3c0c400f1000c0f0f0f00f033fd
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 1577445577
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf2f0c40f1f0cb0fc0ff303c00c003c03f33fc
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf30f83c30fc8ff2ffc80cf
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 1769445577
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbc310cc40f1c3f03fc00c303c03f33fc
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf30f83c30fc8ff2ffc8ccf
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 1833445577
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8f031003c7f032333f003fc000c3c03c303f00ffc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03f0cf0cf0cf3c303e3c3c833f203fc80cc3
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 1897445577
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc333f003fc30ff3cf3c000c3c03cf30f0c0fc
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff32003c7f032ff0c8fc3133ff3cffc3c0c4ff31
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e3ffcbfff20c0f80ff23f3c833f2fcfc83ff2
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3c0fcf0ff3cf0cf0300c0f0303f0cfccf
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 2217445577
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3103c7c32c3f03fc00c303c03f33fc
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf30f83f30fc8ff2ffc8ccf
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 2473445577
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3103c7c32c3f03fc00c303c03f33fc
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf30f83f30fc8ff2ffc8ccf
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 1705445597
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf3c33c0ccf0033c000c00330f00f0c33c
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c40cf13f3c4f0f13c0c7f031003c7f0f1
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2323tll c2323tlr
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33c3ccf3f33ff0cfff30cf0cf0333c3cc3fc30c0cc3fccf8303efc0f8333e3c30cfcc3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 1833445597
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333ff3e0cf8f3e330cc3ef3c7c3203c4030c0f3c3133c7c3e
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 2985469217
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33370ccd33337c00d0c3c730f10333400f13c0c7f0313ccc000300ccc33330fccc300f1
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cff030cf0cff0cfb033e30cf8c0c33c0fbf0320c0fbfccdcf334fccdc00c8033e
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 3625469217
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd03f370fcd0c334c00df003730cd003c730313c0c733f0000c033f03cfc300f1
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf0c33f30cf303cf03fe30ffbc0f30c0fbf032300fb00320ff373fcd3c0c803fe
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 2985509217
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb30dc03430dc3340f1f3c7c3100c0330fcc400d
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf030c0cff33fc3e3cfbcf23ccbf3230fbf3e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 3625509217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd00cbc0d003700df337cf10fc7c3100c03f003c7ff1
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f33ffbffe033ff3e33fbc3ef0c8c3e3cfbcfe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 2985589217
noncomputable def c2329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff1c0f7f3100c0330f0c40f1
noncomputable def c2329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32cff7ffdf0cbcfdfcf40fdc3f43fd
noncomputable def c2329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2329tll c2329tlr
noncomputable def c2329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f8f3efcfbff2f3c83f23fc8c3e
noncomputable def c2329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3ffbffe0f0fccf
noncomputable def c2329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2329trl c2329trr
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tll_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tll.values = true := by
  decide +kernel
theorem c2329tlr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tlr.values = true := by
  decide +kernel
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2329tll c2329tlr (by decide +kernel) c2329tll_closed c2329tlr_closed
theorem c2329trl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329trl.values = true := by
  decide +kernel
theorem c2329trr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329trr.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2329trl c2329trr (by decide +kernel) c2329trl_closed c2329trr_closed
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3625589217
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2fff7c320ff70fdf3f73fdf0f43f1c0f7c3100c03f003c40fd
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3f3333c3cf3ff8cfef3fbff20fc8ff230fbffe
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 5545445217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000cc3ef0fb00ff3c70f133c7c3100c303003c7c32
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 5673445217
noncomputable def c2332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303233c7cf100c80f100c3c31fcc70f1
noncomputable def c2332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbf320ccb3323ccbcf2
noncomputable def c2332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2332tll c2332tlr
noncomputable def c2332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30ccc3f30c3033cfbf3e000c0c3
noncomputable def c2332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf0c3f30f033cccf
noncomputable def c2332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2332trl c2332trr
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tll_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tll.values = true := by
  decide +kernel
theorem c2332tlr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tlr.values = true := by
  decide +kernel
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2332tll c2332tlr (by decide +kernel) c2332tll_closed c2332tlr_closed
theorem c2332trl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332trl.values = true := by
  decide +kernel
theorem c2332trr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332trr.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2332trl c2332trr (by decide +kernel) c2332trl_closed c2332trr_closed
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 5865493217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c7ccf1fc3c700f13c3c40cf1fc0c7c3303c0c40330000c03030c0cc000f1
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f0033cccfbf33ef003c303efc0fb00cdff3c400cdfc0c8333e
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 5865501217
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3233c80cd03c70f1c3373313cc7c3100c0c300cc7f31
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f30f8033c03cccf
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 5865581217
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff1f0f70fdcfc70f10fc7c3100c0c3003c4ff1
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0333ffbffec03cc3e33fbffdcff4ffdf0cbcfe
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 6185453217
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c3c3c3100c303003c00f1
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe00cf00f30fbc3effc7c0df0c8cfe
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 6185509217
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f0c40f100c00f0c3c30f1
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfef0c8c3ef0fbcfe
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 6185517217
noncomputable def c2338tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c0f0f0000c3c0f00c3c3f0f0
noncomputable def c2338tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f031003c4fff00cfc00ff00ffc3fff0
noncomputable def c2338tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c2338tlll c2338tllr
noncomputable def c2338tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f337ff0d3c337f00dfcfc40ff13c034ff0d
noncomputable def c2338tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c8ffcdfff340fcd0cf34f3cdfcf343fcd
noncomputable def c2338tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2338tlrl c2338tlrr
noncomputable def c2338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2338tll c2338tlr
noncomputable def c2338trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc3ffec00cffcfe0c3fbf0fe0f3f833fe
noncomputable def c2338trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcc03f330fccc0f303ccccf33f3cccccf3
noncomputable def c2338trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2338trll c2338trlr
noncomputable def c2338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33fff0f3c33c3f0f0cc3c0f0f3fc3cfc0ffc03c3c0f0c03ccff3f3fcfc00f3c03ffc0f
noncomputable def c2338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2338trl c2338trr
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0x3f3c3f00), c2338t⟩
theorem c2338tlll_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tlll.values = true := by
  decide +kernel
theorem c2338tllr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tllr.values = true := by
  decide +kernel
theorem c2338tll_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c2338tlll c2338tllr (by decide +kernel) c2338tlll_closed c2338tllr_closed
theorem c2338tlrl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tlrl.values = true := by
  decide +kernel
theorem c2338tlrr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tlrr.values = true := by
  decide +kernel
theorem c2338tlr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2338tlrl c2338tlrr (by decide +kernel) c2338tlrl_closed c2338tlrr_closed
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2338tll c2338tlr (by decide +kernel) c2338tll_closed c2338tlr_closed
theorem c2338trll_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trll.values = true := by
  decide +kernel
theorem c2338trlr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trlr.values = true := by
  decide +kernel
theorem c2338trl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2338trll c2338trlr (by decide +kernel) c2338trll_closed c2338trlr_closed
theorem c2338trr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338trr.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2338trl c2338trr (by decide +kernel) c2338trl_closed c2338trr_closed
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 6185589217
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c00f0c3c00f1
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfef0f7c3230fbcfe
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 6185597217
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c3100c00f0c3c00f1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfef0f7c3230fbcfe
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 7721509237
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc33c3103c430c00c00f0c3c0f0c
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33fbcfe333cc3effc7c0df0cbc3e
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 7721517237
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c7f0c0c30f0cf0c400c30300f000c3030c3c3c0c
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33fbcfef03fc3230fbff10fc4ff1f037c3e
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 7721589237
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc33c3103c430c00c00f0c3c0f0c
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333cc3effc7c3df0c8cfe
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 7721597237
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc33c3103c430c00c00f0c3c0f0c
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333cc3effc7c3df0c8cfe
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 7721445257
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc3c7c3230fbf0cf0c730c00c030c3c300f1
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 7785445277
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc30c7c313c33f0c00c030ccc300cc
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cfc3ff0cccf30f83c303cb0f200fb3c3
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 8297445277
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc8c0f2003c7f032ff0c8f0313f0c4330c000c00c300fc30ff31
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33cffcf0ff0c0f0f3c33c303e0f0f8cff230fcbf3f2fffc833c3
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 8425445277
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7ccc30c7c313c33f0c00c030ccc30ccc
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cff3ffccccf30f83f303cb0f2c0fb3f3
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 8617445277
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccf0fcf0f230f8ff3f0cbc3103c4f0c00c030cfc300f2
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 7785445297
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0c3333c003f0c8c3e030c0f1fc33c31cc30030003030c3c330f1
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 7913445297
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0c3333cc3ef0c803e030c0f130c7c313c300300c3330cfc330f1
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 7977445297
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fc33c3103c730c00c30300c30f0c
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc30c00f333fc3ef3c7c3230f80c3
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 8233445297
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c7f30c3c0c4330c000c0033000c30f30c
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccbf03200cc8fcf13c3c7f0f1033c7fcf1
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030c00c33030c333efccc8303efc0fbf33e
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33c3ccf3f33ff0cf3330fccc33c33c0ccf
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 8297445297
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cbfcf2fcccbf032ff0cbff323fcc4fc313ccc43f0c000c0330c3c0c400f1
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33ccfc30303cfccf3330c3f033030c3c3efffc8303e0cc0cc3c3
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8553445297
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03cfc3230fb0f303c7f0cf0c730c00c030c3c330f1
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 8617445297
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0cf0c40f10c3330c00c000cc030f0c
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3ccc0f333fc3330f803330cc0f3
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 7721445337
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8f3313fcc400f10fc30f031000c00c0c0cc30fc31
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3c3e3c33cfccffcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 7785445377
noncomputable def c2358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33310fc30f0313f0c4330c000c0000c030300f0c
noncomputable def c2358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc80c32ff0c800320fcc4ff31003c7f032
noncomputable def c2358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2358tll c2358tlr
noncomputable def c2358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303efcfc8fff2fffcbfcf23c3cbf0f23f3c8f3f2
noncomputable def c2358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf0f0f800c33c33c33cf
noncomputable def c2358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2358trl c2358trr
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2358t⟩
theorem c2358tll_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tll.values = true := by
  decide +kernel
theorem c2358tlr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tlr.values = true := by
  decide +kernel
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2358tll c2358tlr (by decide +kernel) c2358tll_closed c2358tlr_closed
theorem c2358trl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358trl.values = true := by
  decide +kernel
theorem c2358trr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358trr.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2358trl c2358trr (by decide +kernel) c2358trl_closed c2358trr_closed
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 7913445377
noncomputable def c2359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33313ccc4f0310f0c4fc3103c303f0c000c0030c0cc303031
noncomputable def c2359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccbfc323cccbf332fc0c80c323fcc400f13c0c8fc32
noncomputable def c2359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2359tll c2359tlr
noncomputable def c2359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f8fff2fffc8003eff3c8f3f23c3cbf0f23f3cbf3f2
noncomputable def c2359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c33cf3cf3c3fcf3c33c3ccf0f0f800c30c33cfccf
noncomputable def c2359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2359trl c2359trr
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2359t⟩
theorem c2359tll_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tll.values = true := by
  decide +kernel
theorem c2359tlr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tlr.values = true := by
  decide +kernel
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2359tll c2359tlr (by decide +kernel) c2359tll_closed c2359tlr_closed
theorem c2359trl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trl.values = true := by
  decide +kernel
theorem c2359trr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trr.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2359trl c2359trr (by decide +kernel) c2359trl_closed c2359trr_closed
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 7977445377
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313f0c433313ccc43f0c000c0330c03c30f031
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbfc32003c7f032030cbf332
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8303e030f8fff2ff3c8f3f2fcfcbfff2
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf0003c0c0f3c33c33cf
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 8105445377
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55c287ca1001e03c1b440000003281000bbdc297005580002810000740ca040006f70a3c0157bdc28f000280f0a2c0000000060000050e818000007dc28f0abcef70a4c
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e147960001b851e58002800058e2aca0000e080006e14382000b43a1638ab7ef706d15e67bdc1b4405b9f706d12ade7dc1b457999f706d1001fbdc1b4405bef706d1
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2046232273) c2361tll c2361tlr
noncomputable def c2361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16f6ef7bdc2ccdbbdef708b769f7bdc25bda7def70b3369f7bdc203dbbdef70b33680fbdc22dda03ef7080f680fbdc2000bb852eb80f68007dc25bda03ef7080f69f7bdc2
noncomputable def c2361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e67bdee0dc05bef7b837016e7dee0dc007ef7b8372adfbdee0dc0079f7b8372ade7dee0dc05580078170157b851f980004287403001e03ee0dd7999f7b837
noncomputable def c2361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787840744898) c2361trl c2361trr
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737910278558) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fbdc29bdc0fb800f0a1d10a1c0038000), (unpackWindows 8 3 5 0x2af202dd799956f001e02ac0028000), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2046232273) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361trl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trl.values = true := by
  decide +kernel
theorem c2361trr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trr.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787840744898) c2361trl c2361trr (by decide +kernel) c2361trl_closed c2361trr_closed
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737910278558) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 8233445377
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313f0c433313ccc43f0c000c0330c03c30f031
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf332ffccbfc32003c7f032030c80332
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fbfff20c0fbf3f23f3cbfcf23cfc8fff2
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf0030c0cc33c33c33cf
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 8297445377
noncomputable def c2363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313f0c433313ccc43f0c000c0330c03c30f031
noncomputable def c2363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbfc32003c7f032030cbf332
noncomputable def c2363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2363tll c2363tlr
noncomputable def c2363trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0f80c3e0f0f8fff2ff3c8f3f2fcfcbfff2
noncomputable def c2363trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf00c0c00c33c33c33cf
noncomputable def c2363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c2363trl c2363trr
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2363t⟩
theorem c2363tll_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tll.values = true := by
  decide +kernel
theorem c2363tlr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tlr.values = true := by
  decide +kernel
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2363tll c2363tlr (by decide +kernel) c2363tll_closed c2363tlr_closed
theorem c2363trl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trl.values = true := by
  decide +kernel
theorem c2363trr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363trr.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c2363trl c2363trr (by decide +kernel) c2363trl_closed c2363trr_closed
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 8425445377
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c313f0c43f0c0c0c4f03100c30330c000c0300c0f0300f0c
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fccc80c323f0cbfc32003c4f0323ccc43f313fcc7f032
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fbf3f23ffcbfff23f3cbfcf2ffcc8f0f2fc3c8f3f2
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c33cf3cf3c3fcf3c33c3ccf0f0f800f30c33cfccf
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 8553445377
noncomputable def c2365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4fc310ccc43f0c000c0330c03c30f031
noncomputable def c2365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf332ffcc80c323fcc400f1fc0cbfc32
noncomputable def c2365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2365tll c2365tlr
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cfccf003ccf0cf0cf3c0c3efffc8303efcfc8fcf2ff3c8f3f23ffc83c3e
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2365t⟩
theorem c2365tll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tll.values = true := by
  decide +kernel
theorem c2365tlr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlr.values = true := by
  decide +kernel
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2365tll c2365tlr (by decide +kernel) c2365tll_closed c2365tlr_closed
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 8617445377
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3313c0c4fc310ccc40f0c000c0000c0cc303f0c
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2ff0cbf332ffccbf0323fcc400f1000c80c32
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2366tll c2366tlr
noncomputable def c2366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3efffc8303e030fbf3f23f3cbfcf23cfc8fff2
noncomputable def c2366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf0c03c3c0f3c33c33cf
noncomputable def c2366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2366trl c2366trr
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366trl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366trl.values = true := by
  decide +kernel
theorem c2366trr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366trr.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2366trl c2366trr (by decide +kernel) c2366trl_closed c2366trr_closed
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 8873445377
noncomputable def c2367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313f0c433313ccc43f0c000c0330c03c30f031
noncomputable def c2367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbfc32003c7f032030cbf332
noncomputable def c2367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2367tll c2367tlr
noncomputable def c2367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e3ffcbfff20c0fbf3f2ff3c803f23cfc80ff2
noncomputable def c2367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf003cc0ff33c33c33cf
noncomputable def c2367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2367trl c2367trr
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2367t⟩
theorem c2367tll_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tll.values = true := by
  decide +kernel
theorem c2367tlr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tlr.values = true := by
  decide +kernel
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2367tll c2367tlr (by decide +kernel) c2367tll_closed c2367tlr_closed
theorem c2367trl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trl.values = true := by
  decide +kernel
theorem c2367trr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367trr.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2367trl c2367trr (by decide +kernel) c2367trl_closed c2367trr_closed
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
