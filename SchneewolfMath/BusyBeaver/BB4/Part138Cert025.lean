import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2278M : Machine 4 := unpackMachine4 8386331397
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0cc803333cfc0c030400c00c0c3030300fd
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 8386355397
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33200cccf3f0300c100c0c3000300fd
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 8386371397
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf3303f000c0c303cc000c
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0330f040fd0cc8cf3
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 8386379397
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf33000c00c0c303cc3c0c
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c0330f040fd0cc8cf3
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 8386387397
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33ccc0f0fc80fd0cc8033fc33c0c0c30f3000c0c3000300c1
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 8386395397
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0fccc0f00cc0fd0cc8cf33333c0cfc30f3000c0c3000300c1
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 9666251397
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf30304030f03000d
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 9666259397
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf334c0d003700df0370010307c0c00c3c3000070c1
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccf330cfc33f3cf3323ccbc32c0c8c320ccbf32
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 9666291397
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf30304030f03000d
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 9666299397
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cf3333ccff300c83320c34ccd3f34c33
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 9666315397
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0cf333fcc33c0ff000c0c303cc3c0c
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c03303343cd0cc8333
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 9666331397
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccf3003c33233f403230cc03d00040c1303003030c3c30f0300fd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 9666355397
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33ccc0f30cfcfd0ccbc33f0f403d30f7c0c00c3c300304cfd
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 9666371397
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cc03d0cc8ff30307cccff33c0c00c00f0fc303c1
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 9666379397
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf30304030f03003d
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 9666387397
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f233cc03d00c3c0c0304332
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 9666395397
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc040c1ff33f0cf330001f033ff03033f3000c3c30f3c0f0c
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f0f3c00f33ccff3303cc333ccc03233f4ffd0cc80f3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 10949443397
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0038cf30304030f030332
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 10965443397
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0038cf30304030f030332
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 10984643397
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e33cc0c100c3c0c3004332
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 10997443397
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cc33200f8ff30307cccff33c0c00c00f0fc303c1
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 11000643397
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8cf30304030f030332
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 11003843397
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e33cc33200c3c0c03040f2
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 12226291397
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033033433233cfc0cfc3033000c0c303cc00c1
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 12226299397
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc040c1ff33f0cf330001ffc3f30f3c3c3000c0c303cc3c0c
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cff33ccccf3003c33200ccfcd0334ccd00c8c33
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 12226307397
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03333cc00f03040cd00c0c30f030332
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 12226371397
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fc33cccff303f000c0c303cc3c0c
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303ccf303f433200ccff3
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 12226379397
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cccff33c0c00c0c303cc3f0c
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303ccf303f433200ccff3
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 12226387397
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303c30f33cc3f200cc00f03f7f0c0304f3000c0c30f030332
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 14786291397
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03333ccccd03040cd0cc830cfcc3c0c0cc003030c3c303cc3f0c
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 14786299397
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f0cc8c333334fcd00c8f33
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 14786371397
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccff33ff0f033cccf3c03f000c3c3033c0ff0
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f3ff43320f04cfd0ff4333
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 14786379397
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cccff33ff000c3c30f3c3c0c
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc33233f43fd3ff4cf3
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 16069443397
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc1f333fccf0043f0cfc00f000c3030c3c3c0c
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf0e33ccff30cc8c0e0f04fc1ff0430e
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 16104643397
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e33cc0c100c3c0cf004332
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 17346251397
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cc33230cccf3f3340c1333700c00c3c30f033c32
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 17346259397
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d3337ccd00040c100c3c30f0330c1
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3ccc3ffcc8c330ccb3323ccbc33
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 17346275397
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80c100c3c30f0330c1
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cf03f30ffc33ccc8f32fcc8cf3
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 17346291397
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03200ccbf0cd00304f0cd3c0c8330c3cc30f00c000c3f030fc033f30c
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3fff0fc0c3f3c0fff03f0f0fcf0f3fc3cff0333cccbf3320c3cc303f
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 17346299397
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14962474f768003a25000148d2474000469220100012c48804000623491d01df4962320077d2348c801df88d2320077800050c00000000602ed4800018001de01d23200000003201
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf2c49e4c003800abbf000e3a49e4cf768000483000e000de4c003c69279300018910e08000006438200014910e08003cb11a3d000e3a468f4003c691a3d000e3a4b17407b80006aa
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152256309) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa4b188d291a007496251a487494b118d223a440018000), (unpackWindows 4 3 5 0x1ee7bb40038000), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152256309) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 17346315397
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbccdf0c80c100c3c30f030ccd
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3cbc3333cfc3f
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 17346331397
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0ccbc3333cccfdf3f7c0c00c3c300307c32
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 17346355397
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0ccbc3333cccfdf3f7c0c00c3c300307c32
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 18626291397
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10337ccc0c30f0cfc33fcc
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccc0333f37fcd0cc8c33
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03ff3ccff3ffccc3f
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 18626299397
noncomputable def c2322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0cfc33cf000c3c30fcc3ff0
noncomputable def c2322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00040c10037c0d
noncomputable def c2322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2322tll c2322tlr
noncomputable def c2322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cc032f334fcdff34332
noncomputable def c2322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffff333cfcf33fccc3f
noncomputable def c2322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2322trl c2322trr
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322tll_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tll.values = true := by
  decide +kernel
theorem c2322tlr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tlr.values = true := by
  decide +kernel
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2322tll c2322tlr (by decide +kernel) c2322tll_closed c2322tlr_closed
theorem c2322trl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322trl.values = true := by
  decide +kernel
theorem c2322trr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322trr.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2322trl c2322trr (by decide +kernel) c2322trl_closed c2322trr_closed
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 18626371397
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c133f7fcc0f30fcc0304ff0f030cf000c3c300fc3ccc
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3fffccc3f0cfccf3f3cfc330ff43320cccff3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 18626379397
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43c133f7cfdf333fcc00c3c30f0300c1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff3ccff30ccbc3333cfff3
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 21186251397
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3320ccccf303300c100c0cf0f0303cd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 21186259397
noncomputable def c2326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x400ccc0330c0cccc3c0f0f0000c0f0300c3c0f00c
noncomputable def c2326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33700cd3033430cdc0034c00d0030700c10003400cd
noncomputable def c2326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c2326tll c2326tlr
noncomputable def c2326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8c03200ccb0332ccf340032c0f34c3cd0cf370032
noncomputable def c2326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc30f3cc3cc303f30ccc3333cc0cc0333c0ccf3333
noncomputable def c2326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2326trl c2326trr
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c2326t⟩
theorem c2326tll_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tll.values = true := by
  decide +kernel
theorem c2326tlr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tlr.values = true := by
  decide +kernel
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c2326tll c2326tlr (by decide +kernel) c2326tll_closed c2326tlr_closed
theorem c2326trl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326trl.values = true := by
  decide +kernel
theorem c2326trr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326trr.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2326trl c2326trr (by decide +kernel) c2326trl_closed c2326trr_closed
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 21186275397
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040ccf333fcc3fc3c0c00c0cf00fc3f0c
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f03fccf30f343320cccff3
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 21186291397
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333f0c0330ff000c033033c3c0c
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc33303043cd0cc8cf3
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 21186299397
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x4301f333f0c0333fccffc3cf03fc3f3000c3c3033c3c0c
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf30cccf333fcc0320cc83cd0c34ccd3f34c33
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 21186307397
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fc3330f3433233cffcc0333cccf03003033c0ff0fc300c1
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 21186315397
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fc3330f3433233cffcc0333cccf03003033c0ff0fc300c1
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 21186331397
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f300cc3333ccc3fc3c0c00c00f033c3f0c
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff330fc33f0cc833303043c10ff4cf3
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 21186355397
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0333ccc0f33c0c00c0cf03fc3f0c
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30ff43320cccff3
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 21186371397
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc300ccf330ff000c0cf00fc3c0c
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc3330f043fd0cc8cf3
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 21186379397
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff300ccf333c0c00c0cf03fc3f0c
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc3330f043fd0cc8cf3
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 21186387397
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ccc0f33fccf033f0c00c0cf03fc00cc
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf30cc83f20cccff3
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 21186395397
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff300cc3333ccc3fc3c0c00c00f033c3f0c
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff330fc33f0ccccf30f043fd0cc83f3
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 22466251397
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33200cccf3f0300c100c0c3000300cd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 22466259397
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00040c100c3c30f0330c1
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3333cfcf3ccc8f3200cb0320ccbf32
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 22466275397
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf300fc0cd00c3c0c0304332
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 22466291397
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033433233cff0c00c0330f0300c1
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 22466299397
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c1f333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf3333ccff300c83320334ccd3f34c33
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 22466307397
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0cc8cf30304030f0300cd
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 22466315397
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcff330fc3330f3433233cc0c1f333fccf03003033c0ff0fc300cd
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 22466331397
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc8cf300fc0c100c0c0cf0300fd
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 22466355397
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0cc8cf30304030f0300fd
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 22466371397
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cc0fd0cc8ff30307cccff33c0c00c03f0fc303c1
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 22466379397
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf303f43323fcffcc0307f0c00c3c0cf3303c1
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 22466387397
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30fc8cf330fc3fd03040fdf330030f033f0cff30332
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 22466395397
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f0cfc33233cc3f333300c100c3c0cfc300fd
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 23759043397
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0338cf300fc33200c3c0c03040f2
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 23765443397
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc80ce33cff0c00c0330f0300c1
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 23771843397
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0338cf30304030f030332
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 23781443397
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fe33cc03f030433200c0c0cf0300f2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 23791043397
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f8cf30304030f030332
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 23797443397
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cc33203f8ff30307cccff33c0c00c03f0fc303c1
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 23800643397
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf30cc80fe3fcffcc0307f0c00c3c0cf3303c1
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 23803843397
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30ff8cf330fc3f20304332f330030f033f0cff300fe
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 23807043397
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3f303f8cf330fc0c10ccbf0c00c3c0c33300f2
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 25026243397
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fc33f0fcc0f333cc03f0307f0c3333c0c00c0c0c3c30332
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 712667437
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c304ccdf33400100c3c30f0f00c1
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cff320ccb3323ccb00e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 715867437
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32c0380323337ccd0304030f0c3c3cc304332
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 719067437
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc337c3c00c0c30f0c00c1
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c03803333cff320ccb3323cc800e
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 728667437
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c3c00c3c3000040c1
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 744667437
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf03e33cff32ccc8f3200fbccdc304ccd3004030f0c3c3c0304332
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 747867437
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff32ccc8f32c0f8c323337ccd0304030f0c3c3cc304332
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 751067437
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf3fccb3323ccb03ef3370c13337c3c00c3c300304332
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 1986275437
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cf00ffccb3323cc8cf3f3370c13337c3c00c3c300304332
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 4546275437
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3cff32ccc8f3230cc0323337ccd0304030f0c3c3cc304332
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 8386275437
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff33433233cc0c10337c3000c0c30f0f0ccd
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 17346275437
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccf3f3cff32ccc8f32f0ccc323337ccd0304030f0c3c3cc304332
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 21186275437
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c1f0f3cfcfff03f03fc0cf000c3c30f3c3ff0
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc33233ccfcdf3343cdff34ff3
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 706291437
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc3c3cfcc0cf000c3c300cc3cf0
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfcdff343323337ccdf3f3ffc03043cd
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 706299437
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd3034001f3f3ffc0307ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300c83323ccfccd3f37f0d0c34f0d3337fcd
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 4546315437
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbccdc0c833203070c100c3c30f0f0ccd
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f33cfcf303cb0f230ccc0f
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 8386315437
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3cfc30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f3fcc33333cc30fff343cd3f34ccd03040cdf334332
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 9666315437
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0034c0df034001fcf3cfcfff00c1
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc803330cffcdf3343cd3f34032
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f33ccff3003fc0f
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 17346315437
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccf3f3cbc33f0fc332f337c320304030f0c3c3c3334cf2
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 21186315437
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33ccff30cfcfcdff34ccd03043c1f334332
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 22466315437
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33ccff30cfffcd0cc83cd3337ccd3f34333
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 715939437
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0f00c1
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 747939437
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 712747437
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0380c133f7c3c00c3c30c007cfd
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 715947437
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cff32ccc8f32f03b03233f7cfd0304030f0c3c3cc304332
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 719147437
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f7c3c00c0c30f0c00c1
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f03b03333cff320ccb3323cc8c0e
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 728747437
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f038c3df0f7c3c00c3c300304cfd
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 744747437
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3ef0040c100c3c30f0f0cfd
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 747947437
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 751147437
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc330304cfd00c3c30f0f3cfd
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 4546355437
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3cff32ccc8f3230cf03233f7cfd0304030f0c3c3cc304332
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 17346355437
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 706371437
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233cccfdfff00c1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 706379437
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30cc8cf33ff7cfd0ff7ffd0f07ffc0307c3c00c3c30f3f0cfd
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 709587437
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf0f00fc00c3c3030f30fc
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f3bfce33cc3ceccc8f32fccb3ce
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 715987437
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccbcfd00c833203070c100c3c30f0f0cfd
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffce30cccf30f3b3ce00380cec338fce
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 731987437
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7ffc0307cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccfceff38f33fc3830e3c38c0e0cc800ef0383ce
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 741587437
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fef3f43323ffbcfc0307c3c00c3c3033f0cfd
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 744787437
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe33cc3320ff8ffe0304cfd00c3c30f0f3cfd
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 747987437
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfffef0cc3fe33fbcfe3ff8332f3f7c320304030f0c3c3c33f7c3e
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 757587437
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ffbffe33cc3320f04cfdf3f43fe
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 8386395437
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf3fcccf30fcc3cffff43fd3ff4cfdfff00c1f3f4332
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 9666395437
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf433d3cf4301f3f3ffc0304f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3fcc0cff33c0f330ccf3300cbcfd3ff7ffd0cc8cf3
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 21186395437
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcc3ff3ffc3320f04cfdf3f4cf3
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 22466395437
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff30ffcfff0cc8cf30ff4ffdfff43f3
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 709467457
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc00f3c3c03f30f00fc3c3000c303003c33f0
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130343c1cf04fc1c304cc13007c010307cc1
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e3ccbf32003b0320cc8fcd3337ccdff37332
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf3fc3b0ce0c3b30e3c3b3ce
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 709547457
noncomputable def c2406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcc0f3c3cc3f30f00fc3c3000c303003c33f0
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1c304cc13007c010307cc1
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2406tll c2406tlr
noncomputable def c2406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e3ccbf32003bc320cc8ffd33f7cfdfff7332
noncomputable def c2406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3fc3bcce0c3b30e3c3bfce
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2406t⟩
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tll.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tlr.values = true := by
  decide +kernel
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406trl.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406trr.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 709587457
noncomputable def c2407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff00fcc0f3c3cc3f03f0cfc00f000c3030c3c003c
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4fc10f073c1ff070c13307c01fff0c010307cc1
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ecc38c0e003b00ef03b3323ccbffdf3f4ffd0ccbf32
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf33f3bfcef3cfcce0f3b0cefc380ce333b3ce
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2407t⟩
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tll.values = true := by
  decide +kernel
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 712667457
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c304ccdf337001f007c3c00c3c3000040c1
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0cff32c03b332f0c83323cc8c0e
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 712747457
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f03bc330cc8c32f0c8c0e33f7c010307c3c00c3c30c007cfd
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 715851457
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80c1c304ccdf0f0c0100c3c30c0f3c01
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33fcc800e0ccb3323ccb00e
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 715859457
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370c1c034ccd0007c0100c3c30f0f00c1
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc0e30cccf33ccbf32c0c8332ccc8c0e
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 715867457
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf334032f0040c100c3c30f0f30c1
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cf00eccc8f32fcc8c0e
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 715899457
noncomputable def c2413tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc3ea000e7c0078ce7c9d801e3c9f2760078807c9d8000000006018f4800018001e200016300788e7c9d8
noncomputable def c2413tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf3ebc9ce7c3cface739f0c3ebc9ce7c3cfa8e739f0c3ea01ce7c3cfa80739f0c3ea39ce7c30face739f0
noncomputable def c2413tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4190411700720) c2413tlll c2413tllr
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf3e4f91407f4e7cb3d000e3e4f91407f0e7cb3d3c5801f2cf400c0e7cb3d003139f2cf62c78003e2500013e58804000727cb1d3c560000807cfa8f939f0c3eb3e4e7c3cfacf939f00000000c8040788f96d31
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3365794298352) c2413tll c2413tlr
noncomputable def c2413trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13e5b584187f273e553f9fc9cf954187ce73e553f9e01cf9541878e73e553f9e39cf954fe7ce73e55
noncomputable def c2413trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x303e59fa8078800462e000fcb6bd18f16000079200000190e0800072c43820001cb68e0800072dac1e
noncomputable def c2413trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022979449) c2413trll c2413trlr
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf3e5a3acfe7f27cadb000e3e5a3acfe7ce7cadb3f9e39f2b6c187ce7cadb061fc9f2b6cfe7807cadb000f3e5a24c187807cadb000e000e24c00c4f967ea01fd3e59faa2c78000483000e3e5a24c1878e7cadb
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34107647978) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105092955733) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x393e4e7c1cf801f27cb0f969f263e4f939ce731ce601cc0018000), (unpackWindows 9 3 5 0xfe003003c4fe7830f8b1e78b00038000), c2413t⟩
theorem c2413tlll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlll.values = true := by
  decide +kernel
theorem c2413tllr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tllr.values = true := by
  decide +kernel
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4190411700720) c2413tlll c2413tllr (by decide +kernel) c2413tlll_closed c2413tllr_closed
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3365794298352) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trll.values = true := by
  decide +kernel
theorem c2413trlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trlr.values = true := by
  decide +kernel
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022979449) c2413trll c2413trlr (by decide +kernel) c2413trll_closed c2413trlr_closed
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34107647978) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105092955733) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 715931457
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cfdf3f7c0100c3c30f0f00c1
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 715939457
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0f00c1
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 715947457
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cfdf3f7c0100c3c30f0f00c1
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 715971457
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f7ffcf0040c10ff33fc00c3c30f0f0ffc
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc0e30cccf33ccbf32c0c8332ccc8c0e
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 715987457
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb032f3f40320cc80c1c307c3c00c3c30f004cfd
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33f3bfce30cf0ce0f3bc0e0038c0e033b3ce
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 719067457
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc337c0100c0c30f0f00c1
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cf03333ccc0e3ccbf32003bc0e
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 719147457
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c30f0f00c1
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333ccc0eccc8f32fccbc0e
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 725443457
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038cf30cc800e3038c01f004c3c00c003cf0f00c1
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 728667457
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c3c00c3c3000040c1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 728747457
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c0100c3c30f0f00c1
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc332f3f4c32f0c8c0e
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 728787457
noncomputable def c2424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f4030103c0400c13ffc0f03c000c0f0f03cfc3f001
noncomputable def c2424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f303f3833330fcccf00e0fff40c3200cc800ce
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c2424t⟩
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  decide +kernel
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 731867457
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccd00cbc0100c3c30f0f00c1
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0e0cc800ec03bc0e
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 731947457
noncomputable def c2426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf33038332003bc0ef3f40c133f7c3c00c3c30f004032
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  decide +kernel
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 731987457
noncomputable def c2427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c2427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7fc1fc040c1f307c3d
noncomputable def c2427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c2427tll c2427tlr
noncomputable def c2427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800efff40320cc8c0e
noncomputable def c2427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcef3383ce3f38c33
noncomputable def c2427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2427trl c2427trr
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2427t⟩
theorem c2427tll_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tll.values = true := by
  decide +kernel
theorem c2427tlr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tlr.values = true := by
  decide +kernel
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c2427tll c2427tlr (by decide +kernel) c2427tll_closed c2427tlr_closed
theorem c2427trl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trl.values = true := by
  decide +kernel
theorem c2427trr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trr.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2427trl c2427trr (by decide +kernel) c2427trl_closed c2427trr_closed
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 741467457
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cdf0f3c0100c0c30f0c00c1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc3ef0f8cf3fcc803e0ccb3323ccb03e
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 741547457
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3ef0040c100c3c30f0f0cfd
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 741587457
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4cfc00c3c30f0f3cfc
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff8ffefff8cfe0cc8c3ef0fbcfe
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 744643457
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc3ef0f80c100c3c3cf004332
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 747851457
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c80c1c304ccdf0f0c0100c3c30c0f3c01
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3ef0fbc33fcc803e0ccb3323ccb03e
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 747859457
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0c1c034ccd0007c0100c3c30f0f00c1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3e30cfc333ccbf32f0c8332ccc8c3e
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 747867457
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334c32f0040c100c3c30f0f30c1
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0fbc3333cf03eccc8f32fcc8c3e
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 747899457
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b5e000f0940788f14b35000189e28740004f1420100016c5080400052d8a1d3c560000804078e2789d001e34b62740078800058c00000000601af4800018001e201e27400000003201
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3cf14893000f6c5224c003800389301e20011aba2d78000483000e3c5224c000006438200018a10e08003db13c45000e3c4f114003cf13c45000f8a5b114f168000792
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036832442941) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa5b189e003c6296b6293c5078a5b139e263c4c0018000), (unpackWindows 5 3 5 0xf18b5e78b40038000), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036832442941) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 747931457
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0f80c133f7c3c00c3c30f007cfd
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 747939457
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 747947457
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0f80c133f7c3c00c3c30f007cfd
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 747971457
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc332f3f7c3230f80c1fff3c010ff0030f0c3c3c3ff0cfd
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 747979457
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c10f07c3df3f3ffc00c3c30f0f3c01
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfc3ef0cccf3f0c83320ff4ffdfff4c3e
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 747987457
noncomputable def c2441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f7cfdf0cbc0100c3c30f0f00c1
noncomputable def c2441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cc3fef0f8cfef3f8ffe
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2441t⟩
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  decide +kernel
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 751067457
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c304ccdf337c0100c3c30f0f00c1
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc3e3ccbf32c0fbc3e
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 751147457
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c133f7c3c00c3c30f007cfd
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 757547457
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f3c0103040fc00c3c30f0f0cfc
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 757587457
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0307ffcf0043c10ff0cfcf3f3c3c00c03f003f0ffc
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff33ffbcfe0ffbffe03f8c3ef0fbffdf3f4ffd0cc8cfe
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 760667457
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cc1f3040cdf007f0100c3c3cfcf00c1
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf33e3cfbf3e30fbc3e0cc803ec0f833e
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 760747457
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cfcfd0cc8c3e03040fd00c3c3cf004cfd
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 760787457
noncomputable def c2448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fdfcff430fd03f07f03dfc3f4fffcfc004f0fc000c0f03c3cff000c1
noncomputable def c2448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff303ff8fffe0c3ccf0fe00ff80f32ffff403323c0f8f3fe
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2448t⟩
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  decide +kernel
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 8443843457
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320030433c10fc043c01ff007ff010c004fc3c03cf0f03c000c0003c030f3f001
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c33cf0c03c03fe0c3cc3c0f03cf80c3e3f0f8003e033c80ff23c0f830fe
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 11003843457
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf203fc800c100cc800f2fc007fc01000c0f03c3f0f3ff01
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0cf3c30f30c03c3c0f03cf830fe3c0f80c3e3f0f803fe
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 17403843457
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe03fc8f03e0c3f800c1000c0f03cfc0040332
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc30f30cffc3ffe0cff8f3fe03ff8fffe
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 2) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 23803843457
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc0ffe0c3f803fe0c3cc033203fcbf001000c0f03c00304f03e
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
