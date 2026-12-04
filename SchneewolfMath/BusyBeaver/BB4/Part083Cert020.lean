import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c2281M : Machine 4 := unpackMachine4 870255547
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00310ff33fc3ff30fc33f3c3c000303c03f3cfc
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3f233f83fe0f34fcd0fc4ff133340f2
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 870263547
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337c00d0c334f0cd000c7003100000f03cfc0f0c00d
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfccf0fe303cbc0f20c3fbf0fe
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 870295547
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe03c8ccd3f343f200c7cfcfff033c0003c3cfcf00f1
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 870303547
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333340f233f80310003c3cfcf030d
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 870311547
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0df0f3f3c00c7f003303c000000c003c03cc0
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc33e3cf8cfe03c803e3c34ccd00c8c3e
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 870375547
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc8ffd03c8cfe0fc7ffc00c7cfc0003c3c0ff0cfd
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 870383547
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc8ffd03c8cfe33f40310fc7cfc0003c3cfff03fd
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 870391547
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe3ff83f23ff40f233f8cfdfff0031f3f0000f0f0cfc3ff03fd
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 870247567
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f83f300c4000f0f00f2
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 5990247587
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330fcccfe33cbcf2f3f8c3203c80310003c3cc0c70f2
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f3fcfff3c03cccf
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 12390247587
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c323cc80f2f3f3ffc0003c3cfcf0031
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0ccc3f333f8ffe00cc30f
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 14950247587
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33f83f300c4000f0f00f2
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 18790247587
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc330fcfc3ff0c80f20003c3c00c4cfe
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 21350247587
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc00c7cfc0003c3c0ff00f2
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 23910247587
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fcc0f2fff0031f3f0000f0f0cfc3ff03f2
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 25190247587
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc03103cbcfc0003c3cfff0cfe
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 873455207
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f303c80fe33fbc313034031000300030c7c0d
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8553479207
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98e6ce61500019b3a894000000228100019b38a04098800261500127cd9d20004e7367480000000040009880f673002639cd9cc00006736750
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14580f9cda8b167ce73693258007cda8b1603e736932580f9cda00016714e08004804589e00139b3a5162c5800038200000114e08004d9c589e
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1240262981) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13161f39b2f02647ce6cbd316000058b4c58001ecbc09900f9b2f05179ce736800008a748305167ce736a2c5e739cda4c979ce736800038a7483
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x299cd96ec00a1f365bb4c599cd96ec09967365bb026403d96ed3161f365bb4c599ce6cbc0996739b2f00299ce6cbc0991f365bb
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717096751) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315769130202) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce727ce407ce7363e6c03db3670007b38a01140010000), (unpackWindows 6 3 5 0xa0132026298b00048000), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1240262981) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717096751) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315769130202) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 21353479207
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00d000c700313c034f3c00000033c0ccf03f3c0
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8ff0dffc343f0dc3c34cf0df3c373f0d
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c3fbf0fef00cc30fec03c8c0f2f03cb30fe
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fff3f3303ff33f330fcfc3f30cfccf3f3
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 873495227
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f3f0340f203f803130c400c00030003030c0d
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 873495327
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f8031000000c3033c0d
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 873495347
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f800d0000c0c00c7c0d
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 873495367
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe03ccc3e03c803e03fbc0df0c4c0d00c40000030c0c30c4032
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 873495427
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f33037c0d03c8c3c00c7c000000c0000f000d
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 873495527
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffeff37f0df3340f20cc40fc00c4c3c00003c03cf3c0d
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 873495547
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0cd03c8cfe00c7c0d000030030f3f0d
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 873495567
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe00c4c0d000003c30f3c0d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 873503207
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f8c0d00000310037c0d
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2153519207
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03f8cfe0fccc0df034031000300030c40f2
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 873535207
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f8c3d0003c0000c7c3d
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 873575247
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83f3fcf433dccf40f2c0f40310cc4cc000000c03333c3d
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 873575327
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcf40f233f8031000030c3333c3d
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 873575347
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0fcc33dfcf40f200c433100000c03333c3d
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 873575367
noncomputable def c2314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3dfcf4ff133c7cf1ffc4031f0c43cc0000ccc3f33f31
noncomputable def c2314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3fe3cf8cfe3ff80f230fbffdf3f4ffd0cc833e
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2314t⟩
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tl.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314tr.values = true := by
  decide +kernel
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 873575427
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0fcfc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 873575527
noncomputable def c2316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffefff7f3df3f40f20cc4ffc00c4cfc00003c00ff3c3d
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2316t⟩
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  decide +kernel
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 873575547
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffefff7cfd0ff40f2f0f40310cc4cfc00003c03ff3f3d
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 873575567
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe3ff83f2fff40f233fbcfdf0f4cfd3ff000033f03fc00c4ffd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 873583207
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fcbffd03c8cfe0ff4cfdf3f43f10000031f0f4ffd
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 2156647247
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ff3f33c33c03f30c3fbf0fe3cfccf03e003cbc0f2c00c40000f00300031fc0cbf03e
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 2156647447
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8f032fc0c8003100000c03cf00f33031
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c30cfcc33c30fe3c0f8c0fef03f803f3
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 3436735207
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33cf03e0c3f803f3f00f7f032000033000000c400f2
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8556647227
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f0cbf323cc40310cc7f313c333c00c330c000000c00f03f0c
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf0fccffefff8ccf33fbf3e03fbc3effc8c3e3cfbcfe
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 8556647247
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cbcf2f0c83f1cfc7f3203c7f0c00c430c00003003c330f1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3f3333c3cf3ff8cfef3fbc3e3fcbff2fcfbffe
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8556647267
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333c3f333fbcfe3fcf0f2f0c80f2fc300000c30f0c00c7c3e
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 8556647287
noncomputable def c2326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7330c3cc33f30c30c33c30c00000030cc0c30330c
noncomputable def c2326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ef03c8303ecc0fb00f23c0cbf032003c8c0f2
noncomputable def c2326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2326tll c2326tlr
noncomputable def c2326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fccc0f3f03cc03f3fc3f800f30c3fb30fe3c3fb00f3
noncomputable def c2326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cf3f3f0fcc33f3ccfcff3f3
noncomputable def c2326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2326trl c2326trr
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2326t⟩
theorem c2326tll_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tll.values = true := by
  decide +kernel
theorem c2326tlr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tlr.values = true := by
  decide +kernel
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2326tll c2326tlr (by decide +kernel) c2326tll_closed c2326tlr_closed
theorem c2326trl_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326trl.values = true := by
  decide +kernel
theorem c2326trr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326trr.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2326trl c2326trr (by decide +kernel) c2326trl_closed c2326trr_closed
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 8556647327
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf200c7c32fcc830c3c30c0c000000cf033f0c
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c3f3333fccff3f8ffef0fbf3e33fbffe
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 8556647367
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ef3cbff2fccbc323cc80f200cbf0c00c430c00003003c30c32
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c3f3033fccffffbcfe3ffbf3ef0f8f3e33f80f3
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 8556647387
noncomputable def c2329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc80f2f3c8f3230cbc32fccbf0c0c30f0c30300000c0000cf030031
noncomputable def c2329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033cc0ff03cccf0fcfffe00cfcfefcf8cfe3ff800f
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tl.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329tr.values = true := by
  decide +kernel
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 8556647447
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233c7cf1f0cbf3c000033c3cf0031
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c3f3333cffe33fbcfe0ffbffe
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 8556647467
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8ff2fcc80f233cbf3c00c433c00003003cf3c32
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cffefff8cfef0fbf3ef3f83f3
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 8556647487
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3cccfe33cc3f303c8031f0c8f3c000033cfcf3c3e
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 8556647527
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c43313ff3cfc0ff3ffc03f0f3cfcf03c000000c00cf0cfc
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe0fcfccff3fbf3e33fbff203cbcf2f0f8ffe
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 8556647567
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03cbcf2ffc8031f0c8f3c000033cfcf3f32
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c3f3333fccff3f8ffefcf80fe33fbffe
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 8556647587
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf2fcc80f2ffcbf3c00c433c00003003cf3c32
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fffe03cfcfefcf8cfe3ff83f3
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 14956647287
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3ffc0ff3c3fc03f3300cfc033303fcf03efc0c800f2000c40000cc033f00ccc0c830fe
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 14956647327
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cfe0fcc031f0c8c0c000000cf0300f2
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 14956647447
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfe0fcfc3203c80310003c3cf0c7c3e
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 14956647487
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef0cc3f3f0c80f20003c3c00c7c3e
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 14956647527
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc80313ff3ffc0cc4cfcf3f3c3c00003c0fcf03fc
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff83f3f3fccfef3fbc3ef3cbff2fcf8ffe
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 16236655207
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fccfef0f80fef3f80f2f037c3230c4000c000031f0c4c3e
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 16236735207
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cfe0fcfc3df0c80310003c0030f40f2
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 21356647227
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2c03c8c0f2fc0c80031c00c400f23cf3033ccccf30c0cc00003000cf0333f3cc
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffcfccf0ffccfcfc3f30cfccf3f3c0fcff0fe00fcf30fefc0f830fe3c3f8c3f3
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 21356647267
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc3cf33f3cc30f33c3cc0000003ccc0f3033cc
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ef03c8303ecc0fb00f23c0cbf032003c8c0f2
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2344tll c2344tlr
noncomputable def c2344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fccf0fefc3f803f3f03f830fe003fb00fe303fb30fe
noncomputable def c2344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0c3ff30ff3c3fcf3f3f0fcc33f3ccfcff3f3
noncomputable def c2344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c2344trl c2344trr
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344trl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trl.values = true := by
  decide +kernel
theorem c2344trr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trr.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c2344trl c2344trr (by decide +kernel) c2344trl_closed c2344trr_closed
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 21356647327
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cbf32ff303cc3f300313c33c0c0c3000c00003003033f0c
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff83f3f3fccfef3fbc3ef3cbff2fcf8ffe
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 21356647367
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff203c8332fcc8cf20cc7fcc00c43cc00003c03f33c32
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc0f30fcfcff3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 21356647387
noncomputable def c2347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00000c00f00ccc
noncomputable def c2347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3cbf3200c4331f0c80f2
noncomputable def c2347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2347tll c2347tlr
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fc3f3fff8333f3fbc3efcf8cfe3ff833f
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347tll_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tll.values = true := by
  decide +kernel
theorem c2347tlr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tlr.values = true := by
  decide +kernel
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2347tll c2347tlr (by decide +kernel) c2347tll_closed c2347tlr_closed
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 21356647467
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfe0fcc031f0c8ffc00003fcfff00f2
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 21356647487
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cfe0fcc031f0c8ffc00003fcfff00f2
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 21356647527
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2f3c8331f0cbf323ff3ffc00003c00ff0031
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f333ffcfff3f8ffef0fbf3e33fbffe
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 21356647567
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc3203cbffc00003fc3ff0031
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 21356647587
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff2f0cbf3203cbffc00c43fc00003c03ff0331
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffefcf8cfef3f83f3
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 2159847207
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33fbcfe0fcfc3103c8031000300030c40fe
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 3439895207
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccd03034c0cdf0fc7c0f1f33c7cff1f0cc7c031f30c43f00000003300000c7cf31
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3fc3c33cf3f03c03f33c03cf30f0c3f8f3f23ffc8f0f233f3400f23f3c83cfe
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 3439975207
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f4ccfdf3fc7ccf1f0fc40f3d00cc40031f00c433c0000000cc00ff03c0f1
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf3cc3c03f33c03cff0f0c3f8f3f23ffc8f0f233ff400f2033c83cfe
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 8559847227
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfe0fcc03130c400c000300030300f2
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 8559847247
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb331c3c73f13c3003100003003033031
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f33fc8cfe3ffbc0f
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 8559847267
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8031c0cbc320c30f0c0000c0cf033f0c
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0f33cfcf333fbcfef0cc3f3
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 8559847327
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe0fcc031000000c30300f2
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 8559847367
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fc3003100c830c0000c0cf030f0c
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cf803e03cbcf2ffc8c3e
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fcccc33f3f8ffefffbc33
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0fcfff3f03cccf
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 8559847387
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3003c0f20000c0c00c4cfe
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 8559847447
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe0fcfc310000c3c00c40f2
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 8559847467
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc32fcc80f20cf0f3c000030030f0031
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0fffc8cfe3ffbf0f
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 8559847487
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2fcf0031f0c833c0000c3cf0f0f3c
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf333fbc3333cc3f3
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 8559847527
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcccfe3ffbc0f0cc40fc00c4c3c00003c03cf00f2
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 8559847567
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfe0fccc0f00c40f2000003c30f00fe
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 8559847587
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3f03ff0f00c40f2000030030f0cfe
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 14959855207
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0fccc3f33f80f203fbcfe3034c31f0c7c00000300000c7c0d
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 14959903207
noncomputable def c2369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f233f83f30034c0d0003c0000c7c0d
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2369t⟩
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  decide +kernel
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 14959935207
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03c8cfe0fccc3d0003c0000c7c3d
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 14959943207
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f0fc0f233fbcfef0c4c3d0003c0000c7c3d
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 14959991207
noncomputable def c2372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe0fcfc3d03c80310003c0030f40fe
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2372t⟩
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  decide +kernel
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 16239847207
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe0fcc0f20000031f0c4cfe
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 21359847227
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31300c4cf0c0c3303ccc03f030fc0000030000c0f00c00c
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3f00ffc3cfe00fccf03f033c83cf233cc400f20c3c830fe
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 21359847267
noncomputable def c2375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f33f0cc00f3303cc0c33330cc0000000ccc0330f0cc
noncomputable def c2375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fbc0f2000f8c03e003cb00f2000c700313c0c8c0f2
noncomputable def c2375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2375tll c2375tlr
noncomputable def c2375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf303300fcf03f33c3fbf0fec03f830fecc3f83033
noncomputable def c2375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff3c0fff03f0c3fff3f30cfcf33f33cfcc303f
noncomputable def c2375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2375trl c2375trr
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2375t⟩
theorem c2375tll_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tll.values = true := by
  decide +kernel
theorem c2375tlr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tlr.values = true := by
  decide +kernel
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2375tll c2375tlr (by decide +kernel) c2375tll_closed c2375tlr_closed
theorem c2375trl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375trl.values = true := by
  decide +kernel
theorem c2375trr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375trr.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2375trl c2375trr (by decide +kernel) c2375trl_closed c2375trr_closed
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 21359847327
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f33f83f3f0fc031000030c33300f2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 21359847367
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ff30031f0c83cc0000cccf330fcc
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e03cbcf2ffcbc3e
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc33f3f8ffefffbf33
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 21359847387
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcfccfe0fcfc3f00c433100000c033300f2
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 21359847467
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffc00c43fc0000cfcf3f0ffc
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f83f3
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 21359847487
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f33f83f300c400033f00f2
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 21359847527
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0fcccfe3ffbc3f0cc4ffc00c4cfc00003c00ff00f2
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 21359847567
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ff83f333fccfe03c83f23ff000033f03fc00c43fe
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 21359847587
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fcffe0fcff3f03c80310cc4cfc00003c03ff0cfe
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 886343247
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303f40f233fbc3100003cc00c4c3d
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 14966247287
noncomputable def c2385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc0ff0c3f8c03300fcc0031cc0cb300c00000300c00f3000f2
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2385t⟩
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  decide +kernel
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 886255427
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff3f3cff03c3c33f03c0c303cc0cc00000c003c00fc033c0
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfe3ff80fefc340f233fbc0dfcc4c0d0cc403130c7c313cc4f0d
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 886295427
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c8cfe30340310037c0d33f0c3cf0f3c000000c0000f03fc
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 886303427
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f33037c0d03c83fc00c7c3c0003c0033f000d
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 886311427
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3cc030f3f000003c000303c3c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83f300f8c3ef0f8f0dfc34c0d00c4331f0340f2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 886343427
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfef3fbc3df0c4c3d03cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 886375427
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83f3f0f403130f40f2f3f00fc33f0c3c0003c00f0f03fc
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 886383427
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff003133f3cfc0003c00f0f03fc
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc0f20fc8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 886391427
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f303f8cfef3f8f3dfcf4c3d00c4331f0f40f2
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 886255447
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303103cc4cf3c00ff0003103f003fc00000003c00cf00c03c
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffe00fccc0fe0c3f83cfe0f33400f2cffc40f0d0c3340cf2
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 886263447
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c337003130037c00d3cff3f3fc0000003fc0cff00031
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc03f30cfccf3f30c3f8f0fe003c8c0f2f03cbf0fe
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 886271447
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2c0f8cfe00c430d0000cc00ff0ccd
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 886335447
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f233f7cfd33fbffc00c43fc0003c3c3ff3c31
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 886343447
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f233f7cfd33f8031f0c4ffc00003fcfff3c3d
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 2166247487
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c30fecc0cc03f3000c4f03200000c03c00ff000f2
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 8566247487
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfcf3f03fc0cf0f3c0000c3cf0f3f3c
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c3f3f03cccff0cccf303cbc3e33fbcf3
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 14966247487
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef0cc3f300c7c320003c3c0ff00f2
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 889455427
noncomputable def c2402tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19760153bbcc5d800014a197880005288de200014a19760000528000000004031788000508062e000a2523760000528
noncomputable def c2402tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65e337ceef23764df3bbcc5d937ceef31788153bbcc5d8054eef19788153bbc8de2054eef19764df3bbc
noncomputable def c2402tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2436858461116) c2402tlll c2402tllr
noncomputable def c2402tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbc6ef9be33018baa6f8ccbb2ef9be332ecbaa6f8ccc5e337ceef2ecb800a8ccbc6e002a332f1baa6f8cc
noncomputable def c2402tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62e002a6c6ecb800a9b1bc6e002a6c400008b5c2500300116f5000c4df3bd400000008a040003e75c25
noncomputable def c2402tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106231691468) c2402tlrl c2402tlrr
noncomputable def c2402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437609896892) c2402tll c2402tlr
noncomputable def c2402trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ecbaa6f645bb2e0029916f1b800a645062e0029916f1bbe6f9b1bc6ea9be6c418baa6f9b1bb2ef9be6c418bbe6f9b1
noncomputable def c2402trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x137cce080003e6f9e100000114e0818bbe6f645062ea9bd916ecbbe6f645bc6ef9bd9140002a6f9e1
noncomputable def c2402trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237241878085) c2402trll c2402trlr
noncomputable def c2402trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x30054df7a37881537dec5e2054df7b17601537de001337cea7997601537de8dd8054df7997881537de
noncomputable def c2402trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf99d20c00c4df37de0000229d20e378cdf37de8dd937cdf7b1764df37de65e337cdf7b178cdf37de
noncomputable def c2402trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749744039902) c2402trrl c2402trrr
noncomputable def c2402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208244894) c2402trl c2402trr
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215767042481) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9be6054df37aa6f001401140010000), (unpackWindows 11 3 5 0x6018bde37bb2f8bc6378b2f1c5d91bb19760000), c2402t⟩
theorem c2402tlll_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tlll.values = true := by
  decide +kernel
theorem c2402tllr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tllr.values = true := by
  decide +kernel
theorem c2402tll_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2436858461116) c2402tlll c2402tllr (by decide +kernel) c2402tlll_closed c2402tllr_closed
theorem c2402tlrl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tlrl.values = true := by
  decide +kernel
theorem c2402tlrr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tlrr.values = true := by
  decide +kernel
theorem c2402tlr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106231691468) c2402tlrl c2402tlrr (by decide +kernel) c2402tlrl_closed c2402tlrr_closed
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437609896892) c2402tll c2402tlr (by decide +kernel) c2402tll_closed c2402tlr_closed
theorem c2402trll_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trll.values = true := by
  decide +kernel
theorem c2402trlr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trlr.values = true := by
  decide +kernel
theorem c2402trl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237241878085) c2402trll c2402trlr (by decide +kernel) c2402trll_closed c2402trlr_closed
theorem c2402trrl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trrl.values = true := by
  decide +kernel
theorem c2402trrr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trrr.values = true := by
  decide +kernel
theorem c2402trr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749744039902) c2402trrl c2402trrr (by decide +kernel) c2402trrl_closed c2402trrr_closed
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208244894) c2402trl c2402trr (by decide +kernel) c2402trl_closed c2402trr_closed
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215767042481) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 889455447
noncomputable def c2403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc00ff0c3fc03ff000fc00000c000300f0c0fc
noncomputable def c2403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d03fc43ff1cffc433f10c0c7303100fc733f1
noncomputable def c2403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2403tll c2403tlr
noncomputable def c2403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203f343fcdcff3433cd0c33730cd00f3733cd
noncomputable def c2403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333ff83ffe00fcc33fe003f8c0fe0c3f80ffe
noncomputable def c2403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2403trl c2403trr
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2403t⟩
theorem c2403tll_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tll.values = true := by
  decide +kernel
theorem c2403tlr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tlr.values = true := by
  decide +kernel
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2403tll c2403tlr (by decide +kernel) c2403tll_closed c2403tlr_closed
theorem c2403trl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403trl.values = true := by
  decide +kernel
theorem c2403trr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403trr.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2403trl c2403trr (by decide +kernel) c2403trl_closed c2403trr_closed
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 889535247
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f300ff400f20c3f800310000330000c330c03d
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 889535267
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f13fc40310000ccc3f30cf1
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fe3ff8cfe0fcb03ec3f83fe
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 889535447
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fd03c8cfe00c4c3d0003c0033f3c3d
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 889543207
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0f23ff7ffd33f8cfdf3f7c310000031f0f43fd
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 2179047227
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03103cb0f203330cc000000cc030031
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffccccf0fcf3f33fcfccf
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 2179047247
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3cfcc03f30cfcff3f3303cb0031003cbc00c00000c00c000c7c0f2
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 2201447267
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb333100cc43331c00c800310c0c4c00c00000c00030c333031
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33c30cf30fcf300fcc33cccce303ccc0cec33c800ce0333803f3
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 2214247267
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cb0032300c8f0310c0c73031fc0c7f00ccc030f00c30030000030003c0000c0300031
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cf00ffc03c03f33c3cff0f3cc03c30f3fc3f8c0f3cc3f800fe303f830fe3c3fb30f3
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 2233447267
noncomputable def c2412tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x850100001b7db140402567d94d03400071964d5210001c7d9354840095827db405002566df6d014000000000080163d600000200009580002405002566594d034
noncomputable def c2412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x959000000b0a00001f6df6c98000909f6df590000000851c0800007db147020007196533544001c7d94cd5100959f6593504025609f64d4100959b7d93504958f00009f59
noncomputable def c2412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2570094792001) c2412tll c2412tlr
noncomputable def c2412trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x97d93615a25640009f65b8959009f6594e25641b7d9653800096593615a00958009f6cf895906596594e01c51f6594cd8071409f6533601c51b7d94cd895907d96594e
noncomputable def c2412trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2594cd5a1c000064d85c272563c000058bc02560002cf43000013361240c00090021561f0000194cd85c800000851c90300001b147240c00097db1561f
noncomputable def c2412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164447817029998) c2412trl c2412trr
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7784185090870) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1f6df0027db7db09f6db7d909f65f65965965f6536594df64d6593594cd7db140085000080000), (unpackWindows 5 3 6 0x1c00958958f000240000), c2412t⟩
theorem c2412tll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tll.values = true := by
  decide +kernel
theorem c2412tlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlr.values = true := by
  decide +kernel
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2570094792001) c2412tll c2412tlr (by decide +kernel) c2412tll_closed c2412tlr_closed
theorem c2412trl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trl.values = true := by
  decide +kernel
theorem c2412trr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trr.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164447817029998) c2412trl c2412trr (by decide +kernel) c2412trl_closed c2412trr_closed
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7784185090870) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 2179047287
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33c3c8cf2f3c8031c0c40cc000300cc3300f2
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cfffcc00f0fcf3f33fccccf
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 2179055327
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03000d
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 2179063327
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03000d
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 2179079327
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30cf0c0ccf033fc0cc000d003c8c00c000003000000c40033
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 2179095327
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03000d
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 2179103327
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03000d
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 2179119327
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30cf0c0ccf033fc0cc000d003c8c00c000003000000c40033
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 2179135327
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03003d
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 2179151327
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf333cc3203c83f3c0300310000c00003003d
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 2179159327
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3333cc33f0f40f2f0cc03100f7c000000c00c030c3d
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 2179175327
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333c33100f40f2c03330c0000c000300031
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 2179183327
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c80f100f43f2cf3330cc330f000000c00c030031
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 2179191327
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03003d
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 2198247347
noncomputable def c2426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0f203383f3cc300310000300c030c31
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  decide +kernel
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 2201447347
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0f203383f300c4c31000300ccc30331
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 2230247347
noncomputable def c2428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c83313cc40fe00c70cccf3300c00003c0cc30c31
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  decide +kernel
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 2233447347
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc83f103c80fe30c73cc00c730c000300cc330f31
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 2198247367
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c700c0c3330ccc030c000030000c0000c
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f3c3c0cf03380f300c8c3203c83f3
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 2201447367
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc430ccc30031c30000c0003000cc0300c
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f3c3c0cf03380f300c8c3203c83f3
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 2230247367
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc4c31c33030ccc333cc00303c0cf033000003000c30300c
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf0f0fccc0f033c0f203f8c323cc40323cc80f3
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
