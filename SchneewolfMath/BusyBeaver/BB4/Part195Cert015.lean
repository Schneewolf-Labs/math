import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c2280M : Machine 4 := unpackMachine4 15278903217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c034ccdf3340f100c3c3000c70f1
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfef0cfff20fcb3f23fc8c3e
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 14254911217
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbccd33cbcf203c70f100c3c30c0c4ccd
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f8c03f00fc3e3fcbff2c0f8cfe
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 14318911217
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f33703230cb0f100c3c3003c4ccd
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe300f03ecfc8ff2ffc8cfe
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 14382911217
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbccd0fcb0f100c3c3003c4ccd
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003300fcfeffcb03e33f8003
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 14574911217
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccdf334032c3c400d00c3c3003c700d
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe300fff20fcb3f23fcb03e
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 14638911217
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe300f03effc803e33fb3f2f3343f2c3c4030f0c00f13334ff2
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 14702911217
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc0300ff03fc0f8cfe3fcbff200fbcfe
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 14830911217
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c33c0f8ff2ffc8cfe0fc8ccdf3340f100c3c30c3c73f2
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 14894911217
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30cf03e3fcbff233f83f23337ccd03c4030f0c3c31c3c73f2
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 14958911217
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30cf03e3fcbff233f83f2f337c32c3c4030f0c00f133373f2
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 15022911217
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cccfeffcb03ef3fb3f2f3343f2c3c4030f0c00f13334ff2
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 15214911217
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334ccdf3370f100c3c3003c40cd
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30cf03e3fcbff200f8cfe
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 15278911217
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3343f2cfcb0f100c3c3003c4ccd
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3330fccfec0f80fec3fbcfe
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 14126919217
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0c30f1
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03fc0fccfecfc8ff2ffcbcfe
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 14126935237
noncomputable def c2294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c333f0003300c03c30f000c3030f0c03f0
noncomputable def c2294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73ccff300f1c333ccc3c33f0c03303cc
noncomputable def c2294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2294tll c2294tlr
noncomputable def c2294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbccd0fcb3f23fc7ff1f3c43f1cfc4ccd
noncomputable def c2294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffef3f83fecffbc3f
noncomputable def c2294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2294trl c2294trr
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2294t⟩
theorem c2294tll_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tll.values = true := by
  decide +kernel
theorem c2294tlr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tlr.values = true := by
  decide +kernel
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2294tll c2294tlr (by decide +kernel) c2294tll_closed c2294tlr_closed
theorem c2294trl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294trl.values = true := by
  decide +kernel
theorem c2294trr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294trr.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2294trl c2294trr (by decide +kernel) c2294trl_closed c2294trr_closed
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 14126935257
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33fbcfe3fcbccd0fcbff2c3c7f0c03c430c00c3c303c30ccd
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 14126935337
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbc3ffcfffcd0fcbccd03c4ccd3f34cfe
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 14126935357
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000f1fcfc3fff00cc33ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc3cfe3c0fcfc3f3ff3403f23c334fccd3cf3430fe
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 14126935397
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3000f1fcfc3fff00cc303f30fc3c00330000c3f0300ccc3fcf0
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc3cfe3c0fc0c3f3ff3403f23c3340ccd3cf3430fe
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 14126935437
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffefcfcfcdff37ccd03c4ccd0f343f2
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 14126935457
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf10cf0f3c00c3c30f0f3f3c
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffef0fccfff3f83fef3343f233f8ffe
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 14126935537
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf033c3cf00fcffc3cf00fc3f3000c3c3003c3c3c
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccfe3ffbf3fff37ccd3f343f1fff00f133343f2
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 14126935557
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffc0cf0f3cfcf3cf0ffc033000c3c30fcc3c3c
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbc3ffcfffcd0fcbccd0334ccd3f34cfe
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 14126935597
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00fc830fe3c0fc00f1000c3f0300ccf0f0cd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 14254943217
noncomputable def c2304tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x7cd7e061660d40007818598351cd7e061660d4735f5985983500734000380b40007598598357cd7d661660d400006166161d0000206161405f3540000080d00000000314040000000003001cd2c00000c01f6cf00001120000016616140400000e06161d
noncomputable def c2304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xd7cd6166167d7cd7c046061b401cd6166167d7cd5004604d85f354003813611cd5004604d84735f0118186d7cd5206164d85f354598593611cd5206164d84d7cd00021d5135f6c001180f5f354000008451cd5166164d84735400381361
noncomputable def c2304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068447285) c2304tll c2304tlr
noncomputable def c2304trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x7cd7c04603539f35f00380d4e1cd7c04603539f35f81858d4e7cd7d66163538735f81858d4e1cd7c00e03539f35f00875b360001e06163458735f00875b360001c00033458d7cd4606167d0000000c51c080000616147020001d66163458735f59858d4e
noncomputable def c2304trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xd7cd0004548335f6c00083ddcd7cd0000d483007351818516c01cd0e06145b35f343818516cd7cd4606145b007358598516cd7cd4604df520073400002c3cd7cd0e04df5235f3585937d4801cd0e04df520073518137d48d7cd6166145b
noncomputable def c2304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1981613924178) c2304trl c2304trr
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1981154727549) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x4600038118180e06185988185966160004400080000c0000), (unpackWindows 7 3 6 0x1f35f1cd7cd7db35f3401cd0001c0000), c2304t⟩
theorem c2304tll_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tll.values = true := by
  decide +kernel
theorem c2304tlr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tlr.values = true := by
  decide +kernel
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068447285) c2304tll c2304tlr (by decide +kernel) c2304tll_closed c2304tlr_closed
theorem c2304trl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304trl.values = true := by
  decide +kernel
theorem c2304trr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304trr.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1981613924178) c2304trl c2304trr (by decide +kernel) c2304trl_closed c2304trr_closed
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1981154727549) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 14318943217
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a0e0000e080038078b3d39ce0000e09073800038200018b50a040000f16a1d00000000600ef680001800000000ca040778003c35
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de3c5a54df2880038e28c56000100c077800068f000e000de58003e2d479600000194e080005a8538294620001638ef900788da
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2384780592002) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2d8b500018000), (unpackWindows 11 3 5 0x77c9f28ca3101df18ae2b42d0741ce739c0038000), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2384780592002) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 14382943217
noncomputable def c2306tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xa2ae1b9871874f4bd296d874f61d296d8a2acbb98718a2ac0032e38000000006001624000060030240000600269e9368ab0
noncomputable def c2306tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xe2c0031c250000710181d000201c181d000080c0a017cbc19773487cbdcc3734800000030a010000e0c0a01
noncomputable def c2306tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2653907487520) c2306tlll c2306tllr
noncomputable def c2306tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x1652936588d286818e426146a418e42610e2db2c3e5152600031c25001c18e202d001e2c0384d0e2db483e51
noncomputable def c2306tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x28925ce9ae966fa1b98cbd165293690c56345cc3a4ad4744197a4ad6344197a4ad4745cc3a4ad66f8bb98cbd
noncomputable def c2306tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982931308701) c2306tlrl c2306tlrr
noncomputable def c2306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3599182797861) c2306tll c2306tlr
noncomputable def c2306trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x1c80c161600001850e0200006050e02001c0031616288e1d26d4562cdcc66af9288cbd26d4528c4bd26d4528c61d26d45
noncomputable def c2306trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x28c65ce6736288c721a2a628c6335a2ce288c18e5286001d61f262e001e41f262e1650721466a165274d6292
noncomputable def c2306trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7751865878) c2306trll c2306trlr
noncomputable def c2306trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x16522c0487346a4003303b165018e34430e2e01c28333460000120f5260000120f0e2c71028332868003303b
noncomputable def c2306trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x62ce94b7d3b66f8bd25f2f66fa1d25f2f2891b4575030e4db484e7f474418e56876345cc656d748ea9367b17
noncomputable def c2306trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982929657471) c2306trrl c2306trrr
noncomputable def c2306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 973883838991) c2306trl c2306trr
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5010772172021) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 2 7 0x21d22f4a5cea52db487319b45730e2c086e4bb9a4d9b2c80701971c4018e383080c000c000), (unpackWindows 17 2 7 0x18d147459be48e98b328c51a92890a23286949834605940e4c38b001c000), c2306t⟩
theorem c2306tlll_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tlll.values = true := by
  decide +kernel
theorem c2306tllr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tllr.values = true := by
  decide +kernel
theorem c2306tll_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2653907487520) c2306tlll c2306tllr (by decide +kernel) c2306tlll_closed c2306tllr_closed
theorem c2306tlrl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tlrl.values = true := by
  decide +kernel
theorem c2306tlrr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tlrr.values = true := by
  decide +kernel
theorem c2306tlr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982931308701) c2306tlrl c2306tlrr (by decide +kernel) c2306tlrl_closed c2306tlrr_closed
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3599182797861) c2306tll c2306tlr (by decide +kernel) c2306tll_closed c2306tlr_closed
theorem c2306trll_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trll.values = true := by
  decide +kernel
theorem c2306trlr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trlr.values = true := by
  decide +kernel
theorem c2306trl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7751865878) c2306trll c2306trlr (by decide +kernel) c2306trll_closed c2306trlr_closed
theorem c2306trrl_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trrl.values = true := by
  decide +kernel
theorem c2306trrr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trrr.values = true := by
  decide +kernel
theorem c2306trr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982929657471) c2306trrl c2306trrr (by decide +kernel) c2306trrl_closed c2306trrr_closed
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 973883838991) c2306trl c2306trr (by decide +kernel) c2306trl_closed c2306trr_closed
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5010772172021) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 14574943217
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d000c400f1000340c0d
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8303e0f0f800f23f334f3cd3ff3403f2
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfcff033c00cfc033cc0cf03f
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 14638943217
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d000c400f10cc37f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3fc0cfc033cc0cf03f0f3f83c3e0c3f803f23ff3400f20c0f8f003
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 14702943217
noncomputable def c2309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c2309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334030d0cc343f0d030c400f1fcfc3fff0000c40c0d
noncomputable def c2309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c2309tll c2309tlr
noncomputable def c2309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f8303e0f0f830fe3ff3400f20f334fccd3cf3403f2
noncomputable def c2309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f0f0fcfc3f3ccfc303f3f00cf3033fc0cf03f
noncomputable def c2309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c2309trl c2309trr
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2309t⟩
theorem c2309tll_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tll.values = true := by
  decide +kernel
theorem c2309tlr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tlr.values = true := by
  decide +kernel
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c2309tll c2309tlr (by decide +kernel) c2309tll_closed c2309tlr_closed
theorem c2309trl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trl.values = true := by
  decide +kernel
theorem c2309trr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309trr.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c2309trl c2309trr (by decide +kernel) c2309trl_closed c2309trr_closed
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 14830943217
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d000c400f10cc37f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3fcccfc333ccccf03f0f3f83c3e0c3f803f23ff3400f20c0f8f033
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 14894943217
noncomputable def c2311tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17968f4f7e85e5afd3dfa1796bdef7e85e5a01bdfa17968def7e85e5ba7bdfa1796bdfa7d85e5ba7e9f61796807a7d800000000600eb480001805e5a37e9f6179680037e8
noncomputable def c2311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xebc8f4fd353af2fd3f4d4ebcbdefd353af201bf4d4ebc8defd353af3a7bf4d40758003d25000efd5acb40006ad6a1d00016b50a040006ad428100003d5a874003807ab2d
noncomputable def c2311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2311tll c2311tlr
noncomputable def c2311trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3dad4596000fab516580005a8538201d7a7ead940000065382000e000d658eb9e9fa8d901d637ead94eb98dfa8d93ae6fd5a364eb9807a8d93ae6f7ea364075bdfab65
noncomputable def c2311trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d63d5a74c075bf569d33af2f7e9b1cebce9fa6c701d7ab5a74cebcbf566c73af201e9b1c075800048f01d63d47338075bf51cce3af23d59b1cebc8dfa6c7
noncomputable def c2311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31653174478) c2311trl c2311trr
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011883534553) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x69fa7bf437e803d3f561eadab5b56a5ad47e9e3d3f4f7bdef1bde01bc0018000), (unpackWindows 4 3 5 0x3af203ac0038000), c2311t⟩
theorem c2311tll_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tll.values = true := by
  decide +kernel
theorem c2311tlr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tlr.values = true := by
  decide +kernel
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2311tll c2311tlr (by decide +kernel) c2311tll_closed c2311tlr_closed
theorem c2311trl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311trl.values = true := by
  decide +kernel
theorem c2311trr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311trr.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31653174478) c2311trl c2311trr (by decide +kernel) c2311trl_closed c2311trr_closed
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011883534553) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 14958943217
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a4e0000e080038078b3d39ce0000e09273800038200018b50a040000f16a1d00000000600ef680001800000000ca040778003c35
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de3c5a74df3880038e28c56000120c077800068f000e000de58003e2d479600000194e080005a853829c620001638ef980788da
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2384914809730) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2d8b500018000), (unpackWindows 11 3 5 0x77cdf38ce3101df18ae2b4ad2749ce739c0038000), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2384914809730) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 15022943217
noncomputable def c2313tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5a000e894003ca5282d00003a41c740758003a255b5a000e8940004a0e28100014838a05ad4800018000000000600eb480001800000000ca040004a5071d
noncomputable def c2313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ada3a4a4d56d68e929355b5b494a4d5ad6d25293501d63a4a4d5ad6ca5293501d7494a4d4eb6ca52935000e01d20b4075ca529355b5b294a4d4eb6d252935
noncomputable def c2313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025845293) c2313tll c2313tlr
noncomputable def c2313trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d72941aec0758e906bb000f4839658075800048f6b5a000123c00041c5382000e000d659ad680749353ada01d24d56d6807493500000194e08003ca0e596
noncomputable def c2313trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16d680036d36b5a000db4d6d68e926cb6b5a3a49b2dad680746cb6b5b2949b2d6d6d2526cb3adb4949b0ceb680746c35b5b2949b2dad6d2526cb
noncomputable def c2313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011140077251) c2313trl c2313trr
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844301080885) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3a0e92a4a529487484a50a41d28380018000), (unpackWindows 6 3 5 0x1ad6adad3ada03ac0038000), c2313t⟩
theorem c2313tll_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tll.values = true := by
  decide +kernel
theorem c2313tlr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tlr.values = true := by
  decide +kernel
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025845293) c2313tll c2313tlr (by decide +kernel) c2313tll_closed c2313tlr_closed
theorem c2313trl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trl.values = true := by
  decide +kernel
theorem c2313trr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trr.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011140077251) c2313trl c2313trr (by decide +kernel) c2313trl_closed c2313trr_closed
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844301080885) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 15214943217
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d0c334030d030c400f103034330d
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f8303e0f0f800f23f334f3cd3ff3403f2
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfcff333c0ccfc333ccccf03f
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 15278943217
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343f0d3c3340c0d000c400f10cc37f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3fcccfc333ccccf03f0f3f83c3e0c3f803f23ff3400f20c0f8f033
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 14254951217
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccc3f30ff3e0cf8f3e33fbc32f334c32c034030f0c00f133343f2
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 14318951217
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff230cbc320fc8ccdf3340f100c3c30c3c7032
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f0ffcfe300ccc33cfbf3ec0f833eccf8cfe
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 14382951217
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c8f320ccb332fcc8ccd03370cd03c403030c3c30c3c7ccd
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcc3c0ffc03000f003330ccfe3cfbf3e0cf8ff2ffcbc3eccfbcfe
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 14574951217
noncomputable def c2319tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2894ad54f1da252b558ef6044ad577bd8112b550000394ad577bd8008b2d01de000f8d4000000328100000000600ef680001808ef60022cb4f1d8112b55
noncomputable def c2319tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdece0000e0b7bd8000382000e01cad94e738000382d9ce0000e08f1dca52b558ef7294ad54003ca52b55def6894ad540004a52b5501e3294ad577bdca52b55
noncomputable def c2319tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2456086195029) c2319tlll c2319tllr
noncomputable def c2319tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c76000f72a3bd8003dcadef60003688003807ccbe000f295ab180000e56a9e0001295aa7b7bd800058e00012958e0a3bd800058e000e000de5a3bd8000da2
noncomputable def c2319tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23bd8112dcadef6044b72b7bd8072dca01e2044b728f1d8112dca01e201cb728f1d8072dca3c76002372a3bd8008dcadef6002372a3bd8072dca
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830439755210) c2319tlrl c2319tlrr
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2319tll c2319tlr
noncomputable def c2319trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdef7294b7280038e528da01e3294b728f1dca52dca8ef7294b728f1da252dca8ef6894b72b7bd8e52dca3c76394b72a3bd8e52dca01e2894b72b7bda252dca
noncomputable def c2319trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1dca56aee8ef7295abba3bda256aeedef6895abb8078ca56aeedef6045abb8078a256aee000f294a368f1d8116aee8ef6045abb8f1da256aee
noncomputable def c2319trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 975513818) c2319trll c2319trlr
noncomputable def c2319trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c6a394a56e3ba8e5295bdeea044a56c00a8e5295b01ea394a56c00a807295b3c6a044a56e3ba800895bded6000100c077800068fdeea002256e3ba811295b
noncomputable def c2319trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37baca5295b01f2000e5cc07aca5295b3c6b294a56e3baca5295b8eea894a56f7baa25295b002a894a56c07aa25295b3c6a894a56c00aca5295b
noncomputable def c2319trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3829649451355) c2319trrl c2319trrr
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830517689070) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32361491914) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a48948729011200e400200018000), (unpackWindows 10 3 5 0x37bdc77b3c7603c4077ef67d9ce739c0038000), c2319t⟩
theorem c2319tlll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlll.values = true := by
  decide +kernel
theorem c2319tllr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tllr.values = true := by
  decide +kernel
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2456086195029) c2319tlll c2319tllr (by decide +kernel) c2319tlll_closed c2319tllr_closed
theorem c2319tlrl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlrl.values = true := by
  decide +kernel
theorem c2319tlrr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlrr.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830439755210) c2319tlrl c2319tlrr (by decide +kernel) c2319tlrl_closed c2319tlrr_closed
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trll_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trll.values = true := by
  decide +kernel
theorem c2319trlr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trlr.values = true := by
  decide +kernel
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 975513818) c2319trll c2319trlr (by decide +kernel) c2319trll_closed c2319trlr_closed
theorem c2319trrl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trrl.values = true := by
  decide +kernel
theorem c2319trrr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trrr.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3829649451355) c2319trrl c2319trrr (by decide +kernel) c2319trrl_closed c2319trrr_closed
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830517689070) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32361491914) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 14638951217
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f0fccfe3cfbf3e330fccd0fc80f100c3c30333433e
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 14894951217
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccd0fc80f100c3c30f0c7c0d
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cccfe0cf8f3efcfbcfe
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 14958951217
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cccfe3cfbf3ef0cfc3ef0c83f23334030f0c00f1f33433e
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 15022951217
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fccfe3cfbf3e33cfccd0fc80f100c3c30333433e
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 14510959217
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cdfffc000f10ffc0f3f0fcfc0fff03f3c3ff303c3c00c30000c3f030ff0c033f0
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f3f0fc0f3f0f3f803f20c3f83fcd0cf340fcd3ff340f03
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 14574959217
noncomputable def c2325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f03c3c3f0f03f3c3fc30fccc3f030000c030300f0c3ff30
noncomputable def c2325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd3f334300d0f03400cdfffc00c31fcfc03ff03ffc000f1
noncomputable def c2325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2325tll c2325tlr
noncomputable def c2325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cfc030f0f830fe0f3f800f200fc83fcd3cf340fcd3ff34303e
noncomputable def c2325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fcfc333f3ccfc0f3f000fcf03f3cc0c0f033fc0cfc3f
noncomputable def c2325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c2325trl c2325trr
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2325t⟩
theorem c2325tll_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tll.values = true := by
  decide +kernel
theorem c2325tlr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tlr.values = true := by
  decide +kernel
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2325tll c2325tlr (by decide +kernel) c2325tll_closed c2325tlr_closed
theorem c2325trl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trl.values = true := by
  decide +kernel
theorem c2325trr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325trr.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c2325trl c2325trr (by decide +kernel) c2325trl_closed c2325trr_closed
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 14702959217
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd003c4f0cd3ffc3f3f00ffc3fff00cfc0f0f03f3c3fc30000c3f030ffcc0f3f0
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f03cfc3f3f3f0fc0f033c0fc333f0000c30fe0f3f8ffcd03f343fcd00fc80c03
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 14830959217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3c0fc333f0c3f80fcd00fc80f333c3343ff0003c4f0f0000c3f0300cfc033cd
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 15214959217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf13c337fff00ffc0fff0003c433f03cfc0f0f0000c3f0303f3c3f3f0
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcff3f3c0fc333f03cfc30fe0f3f8ffcd03f343fcd00fc80f33
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 15342959217
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf340fcd003c4fff0fffc0f0cdfcfc033f03cfc0f0f0000c3f0303f3c03ff0
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f03fccf03f03cfc0f33033cc30fe3ff3403f20f3f803f3
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 14126975237
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7c0c00c3030f0c00f1
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe0fc8cfe0ffbffe
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 14126975277
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c30f0330f1
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8ff2f0c83f2cfcbff2
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 14126975337
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fccfdf3f43f23033c0c00c3c3000300f1
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 14126975357
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0fccfdf3f43f203c4c3d00c3c30f033c3d
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 14126975397
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233f8c3f03c4cfd00c3c30f033cfd
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 14126975437
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f233f80f100c3c30f0f0cfd
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 14126975457
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfef0c40f100c3c30f0f0cfd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 14126975477
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc320fc8cfe03c4cfd00c3c30f0f3cfd
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 14126975537
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fc3f20fc4cfdf3f4cfe
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 14126975557
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f233f80f100c3c30f0f0cfd
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 14126975577
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c30f0f3cfd
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 14126975597
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f233fbc3f03c4cfd00c3c30f0f3cfd
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 14126983217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffcfd0fc8cfe03c7c3d00c3c30f0c4cfd
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 14254991217
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ffc3ef3c83f233f8cfdf3f703100c3c3003c4cf2
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 14318991217
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0f100c3c3003c4cfd
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef00fc3ecfc8ff2ffc8cfe
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 14382991217
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcfd0fcb0f100c3c3003c4cfd
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fcfeffcbc3e33f8003
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 14574991217
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0ffc3ef0c83f233fbc3d33f40f100c3c3030f7cfd
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 14638991217
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fcc3ef0f8cfe33f7cfd00c3c3003c43f2
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 14702991217
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3e33fbc0333f7cfd00c3c3003c43f2
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 14830991217
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbc3333f7cfd00c3c3003c43f2
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 14894991217
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3f8cfdf3f7c3100c3c3003c43f2
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 14958991217
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc3f2f0f8cfe33f7cfd00c3c3003c7c32
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 15022991217
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbc3333f7cfd00c3c3003c43f2
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 15214991217
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbc3333f7cfd00c3c3003c43f2
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 15278991217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc3e33fbcfe33f7cfd00c3c3003c43f2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 14126999217
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233f8cfd00c3c3003c7cfd
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 14127015237
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73cc3f33fcc03330cc00c3c3000303cc
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8cfef3fb3f233f7cfd0fc8ff2
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 14127015257
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000da8ca0400380736d83bd639b6150ef5b66d854000e96cdb60003a5b9b3c3bd639a5b000004db518000000000600ef58000180000e01e6cf0ef5b6696c0
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77800058f01df36d563c003800379600000194e080005465382000eda8de59eb825b34b501ec000e794077cd2dcad0000d9b6a740778003cad7ae001cd2d407b4d2d9e5
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15129245) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136d52d980736cda39b6696b6691cd2da8c0018000), (unpackWindows 4 3 5 0x1de77ac0038000), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15129245) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 14127015277
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdcf30fcc00c3c300f33fcc
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fecfc8ff2ffcb0fe
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 14127015337
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303cc3c33c0c0c33f0c0033cf0ffc033000c3c30fcc0c0c
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f33f8ffefcfcffdfff4cfdff300f1f3f43f2
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 14127015357
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc7f3cc0ff33ffcc0f333fcccffc3030ccfc33033cc
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f203fc8fcfd3cff4fffd03cf4ff3d3f0f4033d3ccf4f0fd
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcff3f3c3fcfcff3c0fcfc3f0f3f833fe0fff8f33f
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 14127015397
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc7ffcc003c7f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff03cfcf03f3ccfcff3f0cff80ff20c3f8fffd3cff40ffd00fc83ffe
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
