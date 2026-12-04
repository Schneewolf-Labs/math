import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def c235M : Machine 4 := unpackMachine4 22524643227
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x10fc3030cc33030c00c0c0303c0c33c00cc00c3c00c000000030000c3000c3c0
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff033cc03f3030f800f2000f800f30c0c803c1000c83c010c004cc010fc040f32
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 767843227
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f800100030003030c01
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 3267051247
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c3203cf0010000c0c000400d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 3267091247
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c3203cf0010000c0c000400d
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3267099247
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c8c3203cf0010000c0c000400d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 3267171247
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203cc03200f433d30cb301c0043013c300000300c0c00070c1
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 3267179247
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc320cf40320ccb0c1cc040c100040003030f0cc00403d
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 4566243247
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c800e03cf0010000c0c0004032
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 4569443247
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c800e03cf0010000c0c0004032
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 4598243247
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e03ccf3200c8c3200fb301c0043013c300000300c0c00070c1
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 4601443247
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e03ccf3230c833200fb0c1cc040c100040003030f0cc004032
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 5827051247
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c803303cf0010034c0c0000c000004032
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 5827091247
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c803303cf0010034c0c0000c000004032
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 5827099247
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c803303cf0010034c0c0000c000004032
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 5827107247
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c803303cf0010034c0c0000c000004032
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 5827171247
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04f0c00070010300cc00000c003c00c0c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c33303cc00f30c8f3200f433d00c8033
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 5827179247
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304001c0073013300c0c0000c003c00f0c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c33303cc00f0cc8f320cf403230c8033
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 5827187247
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c00403dc0f4ccc0000c003030001
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f303c8cf200cc3f3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 8387043247
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc32c3040323cc8001c004c0c00003003c33301
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 9667043247
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc32c3040323ccb0010c04f0c0000c0c0007301
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10947043247
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c33200c8c323ccb001cc04f0c0000c0c00070c1
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 12227051247
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c004c0c00000c03300f0c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303ccc32c30430d00c8f32
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 12227067247
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3001f330001fc33c0c3c30cccf303f003303c000000c003c00c0c
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c8332c0cbf0d00c8c32cc37c0d0c3700dc30400d3034f0d
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3fccf3333ccc0f3f0cf03330cf0f2fcc80f200cc333
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccffc3f30f3c3c0cff03f00f303fff3cfccff3003c30f
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 12227091247
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f330c830d00c8f32cc04001c004c0c0000cc03c330c1
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 12227099247
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f330c830d00c8f32cc04001c004c0c0000cc03c330c1
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 12227107247
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f330c830d00c8f32cc04001c004c0c0000cc03c330c1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 12227171247
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c004c0c00000c03300f0c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303ccc32c30433d00c8f32
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 12227179247
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001cc04f0c0000cc03030001
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cc3320cf403230c8f32
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 12227187247
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433dc307001cc073c13f30f0c3330fc00000cc03030001
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f33fc83330fccf3203c8032c3f73fd30c8cf2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 16067099247
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03230c80f3c00400d0000c0c0004c0d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 16067171247
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c04f0c00000c030300cc
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8f3203ccf3d00f4c3d0cf4032
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 16067179247
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1cc070c10f040010000c0c3c33001
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc323cf40fd00c8332
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 18627091247
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d00070013034c0c0003c000033c0c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33fc0f330cbc32f0ccc3f
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 18627099247
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320034c0df0340010003c003033001
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0cbc3303cfc3f
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 18627171247
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c0300cc00003c00fc03cc0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70c100f703dc0043013333ccc0007301
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc323ccbf32fcf40320cf733d3cf4c32
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3f03cfcf330fcf3f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 21187043247
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f300cb0c1cf04c320c04001c004c0c00003c03c33301
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 22467043247
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330cb3c100c8332c307001cc04f0c0000c0c00043c1
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 23747051247
noncomputable def c272tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0a004c82c7c1e01320b2907804c82c4c2801320b0004cd7381c00000000400004804481c0012c5ce071307804c82c
noncomputable def c272tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1f35ce0b290a317382c4c1f35ce0b130a317382c4c1ec5ce0b1f07b17382ca41ec5ce0b1f0a317382c
noncomputable def c272tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820183214124) c272tlll c272tllr
noncomputable def c272tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x260262e9360f80002631852000098c400000022014c2935ce0b1f0a4d7382ca42935ce0b00980002611
noncomputable def c272tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1201317080003173382000135cce0a1482e6ba4d8520262e9340982e6ba4d83e0b9ae9340000044382
noncomputable def c272tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265605257805) c272tlrl c272tlrr
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819593025580) c272tll c272tlr
noncomputable def c272trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1ec5cd708004b1735c24c1ec5cd709f0a004c5c27c1e013170a907804c5c24c28013170a90a004c5c2
noncomputable def c272trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2935cd709f07cd735c2a41f35cd708004cd735c24c28c5cd709f0a31735c2a428c5cd709307cd735c2
noncomputable def c272trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819563664834) c272trll c272trlr
noncomputable def c272trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520262e6fc098098b9bf83e0262e6fc000098b9a7a42935cd70800008874830000b99d20c0002e6b9a7
noncomputable def c272trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520b9adf4c0982e6b7d383e0b9adf4e0f8098b7d383e0b9ae6fe1482e6b9bf0260262df4e148098b7d3
noncomputable def c272trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40850864575) c272trrl c272trrr
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133069346242) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307683636674) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae6c5cc0262e6b131601100010000), (unpackWindows 11 3 5 0x14851f0a2614852107c0098520f7c1e983c0048000), c272t⟩
theorem c272tlll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlll.values = true := by
  decide +kernel
theorem c272tllr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tllr.values = true := by
  decide +kernel
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820183214124) c272tlll c272tllr (by decide +kernel) c272tlll_closed c272tllr_closed
theorem c272tlrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrl.values = true := by
  decide +kernel
theorem c272tlrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrr.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265605257805) c272tlrl c272tlrr (by decide +kernel) c272tlrl_closed c272tlrr_closed
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819593025580) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trll.values = true := by
  decide +kernel
theorem c272trlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trlr.values = true := by
  decide +kernel
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819563664834) c272trll c272trlr (by decide +kernel) c272trll_closed c272trlr_closed
theorem c272trrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrl.values = true := by
  decide +kernel
theorem c272trrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrr.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40850864575) c272trrl c272trrr (by decide +kernel) c272trrl_closed c272trrr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133069346242) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307683636674) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 23747059247
noncomputable def c273tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc522c5de4f3148804c93c4ca2c5de4f2328b17793c001375de471328804c93c00000000400004804491c0012c5de472328804c93c
noncomputable def c273tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc530c5de8b714c004ca2d4cb0c5de8b632c3177a2d0264000984532c004ca2d8ca375de4f3148dd7793c0000000880632c004ca2d
noncomputable def c273tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316639701308) c273tlll c273tllr
noncomputable def c273tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9628262f174099098bc5d9464262f176919098bc5da46400098c658a00026318cb175de8b714c5d77a2d946400098c698a0002631
noncomputable def c273tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ca201317280003177382000175dce08004804c5ca9628bbaf17698a2eebc5d0264bbaf1765192eebc5da464bbaf1740000044382
noncomputable def c273tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854552648797) c273tlrl c273tlrr
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1317579225645) c273tll c273tlr
noncomputable def c273trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4cb00131f49328dd775ca8ca375dd72b148dd775ca8ca2c5dd72b148b1775cac5220131728004b1775ca4ca2c5dd728004dd775ca
noncomputable def c273trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x262ee9f14c5d777d20000221d20c0002ee7483c530c5ddf4932c5d777d2c5300131f4932c31777d28cb0c5ddf4a32c5d777d2
noncomputable def c273trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416993159122) c273trll c273trlr
noncomputable def c273trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa628bbaef1e5192eebbc7a464bbaef1e58a2eebbc79628262ef1e98a098bbc70264262ef1e519098bbc7a464262ef1c0992eebbc7
noncomputable def c273trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a2eef8e39464bbbe38e9192eef8e39628bbbe38e98a098f8e39464263e38e919098f8e39628263e38c0992eef8e3
noncomputable def c273trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41080649955) c273trrl c273trrr
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49200039) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416053634506) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaeec5dc0262eeb131601100010000), (unpackWindows 13 3 5 0x62988cb0996298a4b14a46528c809962918ca299440048000), c273t⟩
theorem c273tlll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlll.values = true := by
  decide +kernel
theorem c273tllr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tllr.values = true := by
  decide +kernel
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316639701308) c273tlll c273tllr (by decide +kernel) c273tlll_closed c273tllr_closed
theorem c273tlrl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlrl.values = true := by
  decide +kernel
theorem c273tlrr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlrr.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854552648797) c273tlrl c273tlrr (by decide +kernel) c273tlrl_closed c273tlrr_closed
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1317579225645) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trll.values = true := by
  decide +kernel
theorem c273trlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trlr.values = true := by
  decide +kernel
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416993159122) c273trll c273trlr (by decide +kernel) c273trll_closed c273trlr_closed
theorem c273trrl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trrl.values = true := by
  decide +kernel
theorem c273trrr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trrr.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41080649955) c273trrl c273trrr (by decide +kernel) c273trrl_closed c273trrr_closed
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49200039) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416053634506) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 23747075247
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x45880000a715494580024a06d81c70000270d402580000921171c70000270d5881c00009c3500944249b617000090021181c0002523df6072070d000002000000000000801c70d000002006205400002820000000008401
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x116200000954b0002526d7458d881c00000d2b81c700000342c00000923df272588000926cfc00000841c90300000f7c7240c000900248f620000000841c08000048f7c70200960249b5e09c71c00000d0b
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2577133723773) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x123df0926c00920923c0084000080000), (unpackWindows 9 3 6 0x1162062072071c71c709458009600251000240000), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2577133723773) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 23747091247
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3073c10007001cc04f0c3330f000000c003030fcc
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fcf320fc80f3cf34032c03730dc334c32
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 23747107247
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf07001cc070c13330fcc0000c0c3c30001
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f203cc3f300c8c32cc370cdcf34f32
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 23747115247
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3073c1c004fcc00073013c33fc03033f000003c00f300ccc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fcc03f3ccc3f230cc0f33cc803230cb0cdcc34f0dcf340f2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 23747131247
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd303f4c3fd300073fcc00004c03dccf3330cc0cf30300c000033000cc0303fcc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff003fc00f303fccc0ff0ffcb33f203fc803f20c0cb30320cfcb3ff2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 23747171247
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3301c3070013f300010c04c0c3c30cc000000c03f00ccc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3cc83f203cf3fd00cb33dc0f433dc3f4c32
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23747187247
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc00703dc3f4fcc0000c0c3330001
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fcff230c8cf20fc80f3
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 25027051247
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f33c0c000000c30300cc
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3343cdcf3700d000700100340cd
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3cc3f3cfcf0f330cbc3203cccf3
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 25027067247
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb003230004c00df0034f0ccfc333300c00000300c0c3300001
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ffc0ff3cfcff3f3003fc03f30cfccc0f3cc0c800f3f03cf33f3
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 25027091247
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc32c03403203cc001c004c0c0000c00333000d
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 25027147247
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8c001300f7c03d3c333f0cc00000300c0c3300001
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffcfcc00ff303fc33f3cc0c800f300fccf3f3
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 25027171247
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc04001c0043013030f0c00000c03300ccc
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80f30fcc032c0f433dccf4c32
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1987051287
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c00400dc034c0cf03000c0000c00c030001
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3f0c8033c0cccf3
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 3267051287
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf3f0cb03303cfcf3
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 5827051287
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c034032c0c8001c004c0c0000c00f03000d
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf3c0cc0f3c3cc00f
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 8387051287
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x4c0010c03300c0cc3003c0cc0c033c0000c033000000030000c30033300
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30033ccc330f0c8c03330cccc30d000c8c00d33004c301330343032
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 9667051287
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30004cc010f03330c00c0300001ccc033c00c0c033000000030000c300300c0
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30033ccc330f0c8c03330ccc00320c0c8cc0d30c04c00d30c340c32
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 10947051287
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303200004c00130037300c0cc3330000000300000c033330c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc00cf3033c00f3303cf333200cc83332300cc0cf3
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 12227051287
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33004000130004300c0c30330c00f03000c0c0c033300c30000000c00033000cf00300c0
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30ccc00f3330cc3c32300cc03330c0c8c30d000c8cc0d30c04c00d00c340c32
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 14787051287
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf3f0cb03303cfcf3
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 21187051287
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x4c0010c03303c0ccf003c0ccfc033c00c3c033000000030000c300003c0
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff330cc3c32300cccf330c0c8cf0d000c8c00d03c04cf01330340c32
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 23747051287
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c8000130004c00d0c03033cc000030000cc0003fcc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc00ff303fcc3ff300cc00f30cfc80ff20ffc80ff3
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 25027051287
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc32f0c8032c00400dc037032
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c296tll c296tlr
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 707059287
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00d00007000130034f00c0000330000c033f00c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033300cbc032300cc00f3
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 707091287
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc00d000c8c0330c0300001000003000cc000000d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 710299287
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 713499287
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 716699287
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 719899287
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003cc000e300340032000cc00010c00730000000030000c030000d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 726299287
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 729499287
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 732699287
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200038c0330000430010000330000c030c00d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 735899287
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003cc000e300340032000cc00010c00730000000030000c030000d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 742299287
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f3300340032000f800010c00730000000030000c030000d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 745499287
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0032000f8c0330000430010000330000c030c00d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 751899287
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f3000f8300d000c8c0330003400010c004f0000000330000c030c00d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 758299287
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30010f004300c0f0300001ccc0000c0000033000cf00330c0
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033330ccc333000c80c3230034cc0d30c34003e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 761499287
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c10c00730010c304330cccc30300c000033000cc0300001
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f330cf8c033303cc003e300f80032cf304c00d00cc8033e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 767899287
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0032000f8c0330000430010000330000c030c00d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 1987107287
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c00400dc034c0cf03000c0000c00c030001
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3f0c8033c0cccf3
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3267107287
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf3f0cb03303cfcf3
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 5827107287
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c034032c0c8001c004c0c0000c00f03000d
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf3c0cc0f3c3cc00f
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 8387107287
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3004300c0f030000100c033300000033000cf00330c0
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc3330ccc00f30c0c83c3233034c30d000c8c033
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 9667107287
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300343c0c000040301ccc0330c0000033000cf000300c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc3330ccc00f3030c83c3230c3400320c0c8c033
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 10947107287
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c80001300340032cc030330c0000330000c033330c
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333cccf30033cc0cf003ccc0f30cccb3332300cc0cf3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 12227107287
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034300c0f0300001ccc0030c0000033000cf00330c0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30033ccc3300cccc333030c83c3230c3400320c0c8c033
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 14787107287
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf3f0cb03303cfcf3
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 21187107287
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0130034300c0f0300001cfc0003c0000033000cf00333c0
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccc3333ccc00f3030c83c3233c3400320c0c8c033
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 23747107287
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c00d000c830320cf303fcc0000330000c0300001
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff30ffc0fff003cc0ff303fc83ff2300cc00ff
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 25027107287
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc32f0c8032c00400dc037032
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c323tll c323tlr
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 1987115287
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f000c8c0330c0cc000130034f0000000330000c030300d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8387115287
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f000c8c0330c0cc000130034f0000000330000c030300d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 9667115287
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f000c8c0330c0cc000130034f0000000330000c030300d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 10947115287
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f000c8c0330c0cc000130034f0000000330000c030300d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21187115287
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x100c04300c0030330c00f030fc00ccc00f000000033000cf000f300
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3000fc3c330c0cccc3330ccc0032030c83c0d0c034cc0d30c34c033
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 23747115287
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c833f2000c8c00d0c03400f20ff3030cc0cf30f0000000330000c0300001
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff300fcc0ff30ffc03f303fcc30330ffc8c033003cc003f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 713539287
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f70001cc004c03d3c033f00c0000330000c0300001
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3f0038c033300cbc0323003bc033
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 726339287
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc00f300038c03d000c8c00ecc00400010c00730000000030000c030003d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 729539287
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f3000c8000e300383001cc004300c00003300000004c03d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 758339287
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30330c0033033300000033000cf00030c0
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3040301ccc0730010c0303c0c000073c01
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c333tll c333tlr
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cccc3330cccc33e330f8033e300cc0c3230cf40032330f43cc1cf304c03d00cf4c03e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 761539287
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33043cc1cc00430c1cc304330cccc30300c000033000cc0300001
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f3300f8033e300f4003200cc8c33e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 767939287
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d000073001300f4f00c0000330000c033f00c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033300fbc03e300cc00f3
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 8387147287
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3003f00cfc0330c000c003300000033000cf0033300
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf40c3d330f4c33d000040c01cff00300c0f030c03d
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcb30f2cf3cb33f2cccc83f32cc0cb3c320cccb3f32
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf0333ccccf30f3c00f3330ccc33333cccc0cf
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 10947147287
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c80001300f40032cc030330c0000330000c033330c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333cccf33033c0ccf003ccc0f30cccb3332300cc0cf3
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 21187147287
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0333c003f033f00000033000cf00033c0
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4cc3d03cf40f010c0303c0c00004c03d
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c338tll c338tlr
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcccff03ffc00f3330cccf33303ff3ff2ccfc83ff2cfccb3032030cb3c320cfc8c033
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 23747147287
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303200004c03d000c833cc0000330000c0303fcc
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffc00f303fc83ff2300cc0ff3
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 707171287
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0300cc00f3033cc0ccc0030c0000033000cf00330c0
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc333003cc0c32300cccc3300cf4c33d00c04c03d330f40032
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 710379287
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40301cf300300c0f03000c0cc3033c00000033000ccc000cc0
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc333003cc030e300cccc3330cf400320f304c03d330f40c32
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 713579287
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c62aecb1b2318abb2c6c8c622ecb1b0004abb2c6c0262aecb1b00048bb2c6c02622ecb1b138a800050800000000402b668000100001201130713188bb2c6c
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x138a805d7598e2a0175d6638f005d939003c05764e409c000aed50000000880715b0002eb58e2a000add138a800ab748e2a002add138f005d939
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342848379764) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d96d20f15b000068b8c702ecb7e80002bb2dfa0000221d20e31c0baef5602702ecb7e809c0baef5600000110e080002baef264c702ebbd5931c0bb2dfa
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1318f65b8e38c63d96e38e31c015dacb0013d96e38c098f65b8e38c700176b2c09c015dacbc56c0001aac09c005dacb4c700176b2d31c015dacb
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41875942035) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209390945) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2ba01755d90bb2001401100010000), (unpackWindows 11 3 5 0x118e131c0138c56d1c5538ac6314c6204c40048000), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342848379764) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41875942035) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209390945) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 719979287
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200c38c0330000430c10000330000c030c03d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 726379287
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x73cc00c0303c0ccf00333000000330000300330c0
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033330ccc33330cf400320f304c03d330f4030e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 729579287
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3004300c0f0300001ccc0330c0000033000cf0033cc0
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033330ccc33330cf400320f304c03d330f4030e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 732779287
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc304300c0f0300001ccc0330c0000033000cf0033cc0
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033330ccc333000c80c32300f4cc3d30cf4030e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part036
