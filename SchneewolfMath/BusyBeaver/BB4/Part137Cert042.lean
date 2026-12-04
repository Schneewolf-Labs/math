import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3240M : Machine 4 := unpackMachine4 24821283597
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f3200c8c32f0cbffc0c07cfc00c0cfc3ff00c1
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffc3efcf8ff233cbcf2ffcbcfe
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 24885283597
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3fff0fbcfefff833233c8ffc00c0cfc0304ff2
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 25397283597
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3fff3f8ff2f0fbffe0cc80c10f04cfc00c03f03ff0cf2
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 25461283597
noncomputable def c3243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fffcfe3fcbc3efff83c10cc8ffc00c0cfc0304cf2
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  decide +kernel
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 25525283597
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff83f20cc8cf23ff003033f03fc0304ff2
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 120491297
noncomputable def c3245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f800333c8f32fccbcf20cc8ccdf3340c100c300cc307332
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3245t⟩
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  decide +kernel
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 184491297
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c300c00070c1
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 248491297
noncomputable def c3247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbccd00cb0c100c300c0304ccd
noncomputable def c3247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf2f0fbf320ccb3323cc8cf2
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3247t⟩
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tl.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tr.values = true := by
  decide +kernel
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 312491297
noncomputable def c3248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f800333c8f32fccbcf20cc8ccdf3340c100c300cc307332
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3248t⟩
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  decide +kernel
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 440491297
noncomputable def c3249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33040c1c307cc10c3000cc03033000c3030ccc330c
noncomputable def c3249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c3fcfb33e3cf8003f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3249t⟩
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tl.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249tr.values = true := by
  decide +kernel
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 504491297
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf334032c0040c100c300c00070c1
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 568491297
noncomputable def c3251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334032c0cb0c100c300c0304ccd
noncomputable def c3251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf2f0fbf320ccb3323cc8cf2
noncomputable def c3251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3251tl c3251tr
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3251t⟩
theorem c3251tl_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tl.values = true := by
  decide +kernel
theorem c3251tr_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251tr.values = true := by
  decide +kernel
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3251tl c3251tr (by decide +kernel) c3251tl_closed c3251tr_closed
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 760491297
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc33700c00c0c3000300c1
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf2f0fbf320ccb3323cc8cf2
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 824491297
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323c33430cdcc337f0cd3030400c1c0307c00c000c0c00c0c007c0c1
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fb0033c00fbf0f2000f8f03ecc3cbf3320c3cb3332f0cc833323ccc8f0f2
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 888491297
noncomputable def c3254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf2f0fbf32ccc8f3233cbc32f334c32c304030c0300c13334332
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3254t⟩
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  decide +kernel
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 952491297
noncomputable def c3255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfcf2fcc8cf2f0fb332f334332c304030c0300c13334f32
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3255t⟩
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  decide +kernel
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 1080491297
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340cc10cf043fc130030cf0c000c0c0f033fc000c1
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff33fcfb0033c0fccf03e00cc830f20f3c80f3e
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 1144491297
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f803333c8f32fccbcf20cc8ccdf3340c100c300cc307332
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 1208491297
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0cd3337ccd03070c100c000cc0300cd
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c8c3ef0fb0f23ccbf3203c8cf2
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 312491397
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbccd0ccb0c100c300c0304ccd
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fc3efcc8cf2f3c8003
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 440491397
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ccf2f0f80030304ccd00c000cc030332
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 952491397
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f0f8c333337ccd00c300c0304332
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 1080491397
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373cc03043c1cc300cc00c00f0c0330cc
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfffe30cc333f0fbf3e0cc8cf23fcbcfe
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 120491497
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd033043cc1cf30400c10c304c03c000c0c03030cf330c1
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c3cf30cc33e3ccfb30030f3c8f03ecf33403320c3c8033e
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 2) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 2) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 2) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 184491497
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c303cc0070c1
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 248491497
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbccdc0cb0c100c303c0304ccd
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 312491497
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00fcf2fcc8cf2f0fb332f334332c304030c0f00c13334f32
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 440491497
noncomputable def c3267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03f3cbc3efccb3323cc8cf2f3370c1333703c00c003c0304332
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3267t⟩
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  decide +kernel
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 504491497
noncomputable def c3268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fcf2f0fbf32ccc8f3233cbccdc034ccdc304030c0f00c10034332
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3268t⟩
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  decide +kernel
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 568491497
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334332c337cc10334ccdc30733c030703c00c003c0cf0cc1
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc3fcfb33e3cf8c03f0f803ec0f8cf23ccbf32f3c833e
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 760491497
noncomputable def c3270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3cbc3efccb3323cc8cf2f3370c1333703c00c3c300304332
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3270t⟩
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  decide +kernel
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 824491497
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc337c0100c003cc0f00c1
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f3c8c3ef0fbf320ccb3323cc8cf2
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 888491497
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3cbc3efccb3323cc8cf2f0c8ccdf3340c100c303cc304332
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 952491497
noncomputable def c3273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3333c8f32fccbcf20cc8ccdf3340c100c303cc307332
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3273t⟩
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  decide +kernel
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 1144491497
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340c100c003cc0f30c1
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 1208491497
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83fc10c3343ccd003040cc1000c0c03c33cf033c1
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff333ffb3033ccfccff3e0f3c8f03e03cf8c0fe
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 440491597
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fc3e0cc8cf2fcfb33c030703c00c03300cf0ccd
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 1080491597
noncomputable def c3277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcff00c10f070fc00c03f0c0f03fc
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fff8cf30fcfc3e0cc8cf23fcbcfe
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3277t⟩
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 1336515217
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec03ccf23ccbf32f3cbccd0ccb0c100c00c13337332
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 2616515217
noncomputable def c3279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334032c0cb0c100c00010304ccd
noncomputable def c3279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3279t⟩
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  decide +kernel
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 5240515217
noncomputable def c3280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ff3cbf3233cbc3ecccbccd0ccb0c100c00c13334f32
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  decide +kernel
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 5880515217
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c334ccdf3370c100c0c3003040cd
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003fcf23ccbf3233cbc3e
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 14136515217
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370c100c0c3003040cd
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e00fccf2ccc8f32fccbcf2
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 15416515217
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f3370cd3334332f3070c13304f0100c0c0103040cd
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f3cfbf3ec0ffc3e0cf803e33cbcf2c0fb33e
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 18680515217
noncomputable def c3284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff0f8c3333c8f32fccbcf20cc8ccdf3340c100c3c30c307332
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3284t⟩
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  decide +kernel
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 120531297
noncomputable def c3285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0f80030304ccd00c000c0c30332
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3285t⟩
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  decide +kernel
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 632531297
noncomputable def c3286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc3efcf8003333433200c030c0304cf2
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3286t⟩
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  decide +kernel
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 760531297
noncomputable def c3287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330cc0c33300c00c30c30ccccc0c3300ccc00330000c33030c0cc0300c
noncomputable def c3287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd33334f0cd0c33730cd033343cc1cf3070cc1c03040cc133304c0cd
noncomputable def c3287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3287tll c3287tlr
noncomputable def c3287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf23f3c8f0f20c3cb30f20f3c8c3320ccc80332cf334fccdc0ccb3332
noncomputable def c3287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf3333ccc0f3003cf00f3033ccf33efccfb033efc0f8033e30cf8c033
noncomputable def c3287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3287trl c3287trr
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30ccc00), c3287t⟩
theorem c3287tll_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tll.values = true := by
  decide +kernel
theorem c3287tlr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tlr.values = true := by
  decide +kernel
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3287tll c3287tlr (by decide +kernel) c3287tll_closed c3287tlr_closed
theorem c3287trl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trl.values = true := by
  decide +kernel
theorem c3287trr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trr.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3287trl c3287trr (by decide +kernel) c3287trl_closed c3287trr_closed
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 1272531297
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcfcfe3fcbc3efff8fcd0cc80c100c030c3334cf2
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 120531397
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf2f0fbf3e0304ccd00c03300c30332
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 248531397
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c30f23c0f830cd000c0030c003040332
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 440531397
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbc3efcf8ccd00c030c0304332
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 632531397
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cbc3efcf8ccd00c030c0304332
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 760531397
noncomputable def c3293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e00cccf23334332f0f830c030433000c0c303cc00cd
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3293t⟩
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  decide +kernel
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 824531397
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf803333c803ef0f80c13334c0100c030c3c04332
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 1080531397
noncomputable def c3295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3fbffef0f8cf23fcbf3e3f343c1333430c00c00f00304332
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  decide +kernel
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 1144531397
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cbc3efcf8ccd00c030c0304332
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 1208531397
noncomputable def c3297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8033f0f8cf230f8f3e0cc80cd333430c00c033003040f2
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  decide +kernel
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 1272531397
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f3f3fbc3efcfbffe33c8fcd0cc80c100c030c3334ff2
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 120531497
noncomputable def c3299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc3343cc1cc3040cc1cf304c33c00304c03c000c0c03000cf030c1
noncomputable def c3299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c33ccfb3003cc30cf03e00cf830f2cf33403320f3c8c33e
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3299t⟩
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tl.values = true := by
  decide +kernel
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299tr.values = true := by
  decide +kernel
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 2) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 760531497
noncomputable def c3300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf333cbccd0ccbc3e0304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3300t⟩
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  decide +kernel
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 120531597
noncomputable def c3301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0fbf3e0304ccd00c003c0cf0332
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3301t⟩
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  decide +kernel
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 184531597
noncomputable def c3302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e030c33233cbc3e003430d00c033c0304ccd
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3302t⟩
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  decide +kernel
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 248531597
noncomputable def c3303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e030c03ef0f833e333433200c033c0304cf2
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3303t⟩
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  decide +kernel
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 440531597
noncomputable def c3304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccf2f0fbf3e0304ccd00c03300cf0332
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3304t⟩
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  decide +kernel
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 568531597
noncomputable def c3305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333cbc3efcf8ccd00c033c0304332
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3305t⟩
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  decide +kernel
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 632531597
noncomputable def c3306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030fc3efcf8003333433200c033c0304cf2
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3306t⟩
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  decide +kernel
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 824531597
noncomputable def c3307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80f30cc8cf2f0f8c0d3c3433c00c003c0304ccd
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  decide +kernel
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 888531597
noncomputable def c3308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e33c8c3e3cf80cd333433c00c03300304332
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3308t⟩
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  decide +kernel
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 1080531597
noncomputable def c3309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3fbffef0f8cf23fcbf3e3f343c1333433c00c03f00304332
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3309t⟩
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  decide +kernel
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 1144531597
noncomputable def c3310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff80f3fcf8ff2f0fbcfe0cc8ccd3f340c100c033c0f04cf2
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3310t⟩
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  decide +kernel
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 1208531597
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f34fcd0cc80c100c03300cf0ccd
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefff8cfe3fcbc3efcfbcfe
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 1272531597
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f3fbc3efcfbffe33c8fcd0cc80c100c033c3334ff2
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 1336555217
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff830ff0f8cf23fcbcfe3f343c133343f000c00f00304332
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 2616555217
noncomputable def c3314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f33cbc3e33340300304332
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3314t⟩
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  decide +kernel
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 4280555217
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cf3e30fbc3efcf833203c80cd00c00c13334cf2
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 4920555217
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83cd3f343320f040cd00c00f00304ccd
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fcfe3ffbffe3cfbf3e3fc8c3ef0f8cfe
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 5560555217
noncomputable def c3317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3efcf80c3333433200c03300304cf2
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3317t⟩
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  decide +kernel
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 6200555217
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f03cc3f3f3f8ff2f0fbffe0cc8ccd3f340c100c03f00f04cf2
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 7736555217
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3efcf833200c00c13334cf2
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 9016555217
noncomputable def c3320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab6b3741cd4eba80137353aeb0741cd6adac1d07353aeb3741cd4003800972d000f0741cb400025d020100000000600000000320100010740804003cdd072d
noncomputable def c3320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab6a0025ae8ebaa5d06ba5d5a0002699b5680009a63aea0025ae8003a5d0592000f0741648075800048e00000190e080003a04382000e000d648003cdd0592
noncomputable def c3320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871249717) c3320tll c3320tlr
noncomputable def c3320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d5ae83ab09b56ba0eac25d5a04bab09b56812eac201d6e83ab08eba80136baab6a004dae8ebacdd06ba3aeb0741aeaadac1d06baab6b3741ae8075812eac2
noncomputable def c3320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d5a09ba15db56826e8575d5ae83a15db56ba0e85701d609ba15c000012e81f0000e83a07d75680009ce5d5a09bab09b56826eac26d5a0002738075ba0e857
noncomputable def c3320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31543716546) c3320trl c3320trr
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944910821050) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x9cdd083a097401373a0e025c00240018000), (unpackWindows 7 3 5 0x156d4ebab6ad5d5a03ac0038000), c3320t⟩
theorem c3320tll_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320tll.values = true := by
  decide +kernel
theorem c3320tlr_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320tlr.values = true := by
  decide +kernel
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871249717) c3320tll c3320tlr (by decide +kernel) c3320tll_closed c3320tlr_closed
theorem c3320trl_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320trl.values = true := by
  decide +kernel
theorem c3320trr_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320trr.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31543716546) c3320trl c3320trr (by decide +kernel) c3320trl_closed c3320trr_closed
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 2) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944910821050) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 10296555217
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3ffc3e00c3c0c3e3c0fbf03e3f0f830f200cc833323c33400300030430cd030c8f0f2
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 2) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 11960555217
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0fbf3e000c33200c00c13334cf2
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 12600555217
noncomputable def c3323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff8033fcf8ff2f0fbcfe0cc8ccd3f340c100c00f00f04cf2
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3323t⟩
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  decide +kernel
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 14520555217
noncomputable def c3324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffffe0c0ff3e3fcbc3ef3f83320f34fcd030403033c0ff03334cf2
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3324t⟩
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  decide +kernel
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 15160555217
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0f04ccd0f34ff000c00f033c00c1
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffffe0ccff3e33c8ff2f0fbcfe
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 15352555217
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f34fcd0cc80c100c0cf03fc0ccd
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f30fcfffef0fbf3ef3f8333
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 15416555217
noncomputable def c3327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc3e0cfbf3e333433200c00c13304cf2
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3327t⟩
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  decide +kernel
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 16696555217
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f33cbc3e33340300304332
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 20536555217
noncomputable def c3329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff833ffcf8ff2f0fbcfe0cc8ccd3f340c100c00f00f04cf2
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3329t⟩
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  decide +kernel
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 21816555217
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3efcf833200c00c13334cf2
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 23480555217
noncomputable def c3331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcf3e30fbc3efcf833203c80cd00c00c13334cf2
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3331t⟩
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  decide +kernel
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 24120555217
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23334fcd0cc83c100c00f003040cd
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0cccf3e3fc8c3ef0fbf3e
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 24760555217
noncomputable def c3333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc3efcf80c3333433200c03300304cf2
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3333t⟩
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  decide +kernel
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 25400555217
noncomputable def c3334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffff80f3fcf8ff2f0fbcfe0cc8ccd3f340c100c03f00f04cf2
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3334t⟩
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  decide +kernel
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 120571297
noncomputable def c3335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb00333c8f32fccbcf20cc8cfdf3f40c100c3c0cc307332
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3335t⟩
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  decide +kernel
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 184571297
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303233f7cfd00c80c100c3c0c00070c1
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 248571297
noncomputable def c3337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfd00cb0c100c3c0c0304cfd
noncomputable def c3337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3337tl c3337tr
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3337t⟩
theorem c3337tl_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tl.values = true := by
  decide +kernel
theorem c3337tr_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tr.values = true := by
  decide +kernel
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3337tl c3337tr (by decide +kernel) c3337tl_closed c3337tr_closed
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 312571297
noncomputable def c3338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f0f800333c8f32fccbcf20cc8cfdf3f40c100c3c0cc307332
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3338t⟩
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  decide +kernel
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 440571297
noncomputable def c3339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec00c33233f7cfd33cbc0c0307c3000c0c3030300fd
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3339t⟩
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  decide +kernel
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 504571297
noncomputable def c3340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330fbc3e33cbcfd0cc803e03f7c010307c0c00c0c0c3004cfd
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3340t⟩
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  decide +kernel
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 568571297
noncomputable def c3341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec00fc320cc8cf233f7cfd00c3c0c0304c32
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3341t⟩
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  decide +kernel
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 760571297
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f7c0c00c0c3030300c1
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 824571297
noncomputable def c3343tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6dc2400001006372312539c640076c494e72117289000004017155c00002910001b12539c640000000000c01c55f000011100076c000070d1b72312539c64
noncomputable def c3343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x76c012539c476dc94e663557237253998d54001b00494e710001c000d6d34000794e85b4d0000253991004000094e65b1d7155c012538a406dc94e66355
noncomputable def c3343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c3343tll c3343tlr
noncomputable def c3343trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1b700004949800070000d3120001e53994c4955ca000125260000000c41c080000399107028dc5400115df5b71500011f958dc5400047e5401d300000d0e
noncomputable def c3343trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x72370012554ec76dc0000090301b70012554ec76dc0049553b00000494e65b800071253996e6dc54494e657a37151253995e0074c494e859955ca00000903
noncomputable def c3343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 130687264957734) c3343trl c3343trr
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482775799191421) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x49653991253800040000c0000), (unpackWindows 13 3 6 0x237236dc8dc8dc1db7006dc0076c001b7155e37156dc5555ca0001c0000), c3343t⟩
theorem c3343tll_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tll.values = true := by
  decide +kernel
theorem c3343tlr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tlr.values = true := by
  decide +kernel
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c3343tll c3343tlr (by decide +kernel) c3343tll_closed c3343tlr_closed
theorem c3343trl_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343trl.values = true := by
  decide +kernel
theorem c3343trr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343trr.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 130687264957734) c3343trl c3343trr (by decide +kernel) c3343trl_closed c3343trr_closed
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 2) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482775799191421) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 888571297
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f0fbf32ccc8f3233cbc32f3f4c32c304030f0300c133f4332
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 952571297
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfcf2fcc8cf2f0fb332f3f4332c304030f0300c133f4f32
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 1144571297
noncomputable def c3346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c304ff0c00304f30c000c0f00c0cc303f0c
noncomputable def c3346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80cfd0f3f4ffc10cf04f3c10ff0430fd
noncomputable def c3346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c3346tll c3346tlr
noncomputable def c3346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfc3f333fcfccf3f03ccccf330fcfc0330fcf8ff3e3ccf83cf23c0f8333e03cf8c0f3
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3346t⟩
theorem c3346tll_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tll.values = true := by
  decide +kernel
theorem c3346tlr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tlr.values = true := by
  decide +kernel
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c3346tll c3346tlr (by decide +kernel) c3346tll_closed c3346tlr_closed
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tr.values = true := by
  decide +kernel
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 1208571297
noncomputable def c3347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf2f3cbc3e33f7cfd00c3c0c0304332
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3347t⟩
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  decide +kernel
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 120571497
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf3f33cf0cf0333ccccf3c03c3c0f3c030000c0c030300f0c33c
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f40cfd3f307fcc10c3f40cc10f304f0c10c30730c1fc3073cc1
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfbc33e0f3c8f03e00cfbfcfd00ccb3cfdf33f43cfd3f3f430f2
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc3ff30cf0c3fc30f3cc3cc00ff003cccf8f33efccfb30c3
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 2) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 184571497
noncomputable def c3349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0c833233c8cfdf3f700100c3c3c0304c32
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3349t⟩
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  decide +kernel
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 248571497
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdc0cb0c100c3c3c0304cfd
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 312571497
noncomputable def c3351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fcf2fcc8cf2f0fb332f3f4332c304030f0f00c133f4f32
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3351t⟩
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  decide +kernel
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 440571497
noncomputable def c3352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33233cbc3e0304cfd00c0c3cf0f3cfd
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3352t⟩
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  decide +kernel
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 504571497
noncomputable def c3353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f433233c8c3df0f7c3c00c3c300304cfd
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3353t⟩
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  decide +kernel
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 568571497
noncomputable def c3354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc030cc8cf230f80fd33f7c3c00c0c3c0307cfd
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3354t⟩
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  decide +kernel
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 760571497
noncomputable def c3355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3355t⟩
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  decide +kernel
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 824571497
noncomputable def c3356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cccf2f3f433230f80c103f7c3c00c0c3cf004cfd
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3356t⟩
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  decide +kernel
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 888571497
noncomputable def c3357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e33f7cfd00c3c3c0307c32
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3357t⟩
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  decide +kernel
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 952571497
noncomputable def c3358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f8cfd00c3c3c0307cfd
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3358t⟩
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  decide +kernel
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 1144571497
noncomputable def c3359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f8cfd00c3c3c0307cfd
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3359t⟩
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  decide +kernel
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 1336595217
noncomputable def c3360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3ccf030fc3c0f0000c3c030303c0ccf0
noncomputable def c3360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff04f3c10ff040cc1f3fc000c13c30433c1
noncomputable def c3360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c3360tll c3360tlr
noncomputable def c3360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3cf30f0fc3cf00f0fcf8ff3e0cc3cf33e3c0f8333e0c3c80cfd0f3f403320f3c80f3e
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3360t⟩
theorem c3360tll_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tll.values = true := by
  decide +kernel
theorem c3360tlr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tlr.values = true := by
  decide +kernel
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c3360tll c3360tlr (by decide +kernel) c3360tll_closed c3360tlr_closed
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360tr.values = true := by
  decide +kernel
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 2) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 2616595217
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef03fc320cc8cf233f7cfd00c30010304c32
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 5240595217
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff3cbf3233cbc3ecccbcfd0ccb0c100c00c133f4f32
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 5880595217
noncomputable def c3363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3f4cfdf3f70c100c0c3003040fd
noncomputable def c3363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fcf23ccbf3233cbc3e
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3363t⟩
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tl.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tr.values = true := by
  decide +kernel
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 7736595397
noncomputable def c3364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbc3e003ccfd00c0c0c0304332
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  decide +kernel
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 7736595597
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cff0fbf3ef03ccfd0cc8c3c00c03300304cf2
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 9080595217
noncomputable def c3366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc0c3f0f0fc0cff0f03c0ccf0000c3c030303c3ccf0
noncomputable def c3366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4303d030f43c3d3cf043fc13c3040cc10cf04ffc1
noncomputable def c3366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3366tll c3366tlr
noncomputable def c3366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf8f33e03cf83f3e0f3c8f03e0f3f403320c3c8333e
noncomputable def c3366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0cc3cf30f0fc3cff030cc0cf3030fc0cf00f
noncomputable def c3366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c3366trl c3366trr
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3366t⟩
theorem c3366tll_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366tll.values = true := by
  decide +kernel
theorem c3366tlr_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366tlr.values = true := by
  decide +kernel
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3366tll c3366tlr (by decide +kernel) c3366tll_closed c3366tlr_closed
theorem c3366trl_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366trl.values = true := by
  decide +kernel
theorem c3366trr_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366trr.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c3366trl c3366trr (by decide +kernel) c3366trl_closed c3366trr_closed
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 2) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 9720595217
noncomputable def c3367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0fbc3d33f40c100c3c3030f7cfd
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3367t⟩
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  decide +kernel
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 11960595217
noncomputable def c3368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0cc8cf200c00c133f7c3e
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  decide +kernel
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 12600595217
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff20f04cfd00c00f00304ffd
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ff3fbffe00cfc0f
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 14136595217
noncomputable def c3370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cc8cf2f0f8cfd00c3c300307cfd
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3370t⟩
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  decide +kernel
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 15416595217
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33c8c3ef0f8cfdf3f40c100c3c0103f4332
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 18680595217
noncomputable def c3372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3372t⟩
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  decide +kernel
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 20536595397
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfd3ff43323f300c100c00f033303c1
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffffef0fbf3ef3fbc3f
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 20536595597
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04cfd3ff4ffc00c03f033f00c1
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffffe3fcbc3ef3fbc3f
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 24760595217
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8cf23fcbc3e33f4ffd00c03300304332
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ffff83c3f0fccff
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 25400595217
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23ff433233c83c100c03f00304cfd
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3fbffe0fcccff
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 120611397
noncomputable def c3377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3fbffe3fc833233cbc3e33f40c10f043f000c00f00f30ffd
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3377t⟩
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  decide +kernel
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 184611397
noncomputable def c3378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0fc3e33c8ff2f3f8cfd3ff40c100c03cc0f04332
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3378t⟩
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  decide +kernel
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 248611397
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfd0ff4ffd03043c100c03f00f300fd
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcfe3ffbffe30fbc3e33c83f23fc8cfe
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 440611397
noncomputable def c3380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0ff3e3fcbc3ef3f8ffd0cc80c100c03cc33f4cf2
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  decide +kernel
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 632611397
noncomputable def c3381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303f3fbc3efcfbffe33c8ffd0cc80c100c03cc33f4ff2
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3381t⟩
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  decide +kernel
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 760611397
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f04ff000c0cf00fc03cc
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfefff8ff23ff433233cbc3e
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 824611397
noncomputable def c3383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcfefff833e3fcbc3efcf833233f4ffd33040300f300c13f04cf2
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3383t⟩
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  decide +kernel
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 888611397
noncomputable def c3384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83333fcbc3ef3f8ffd0cc80c100c03cc33f4cf2
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3384t⟩
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  decide +kernel
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 1080611397
noncomputable def c3385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3fbffef0f8cf23fcbf3e3ff43c133f43cc00c00f00304332
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  decide +kernel
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 1144611397
noncomputable def c3386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccff3e3fcbc3ef3f8ffd0cc80c100c03cc33f4cf2
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  decide +kernel
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 1208611397
noncomputable def c3387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f4cfd3ff40c100c03f00f303c1
noncomputable def c3387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcfbcfefffbc3e33c8ff230f8f3e
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tl.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tr.values = true := by
  decide +kernel
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 1272611397
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3f3fbc3efcfbffe33c8ffd0cc80c100c03cc33f4ff2
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 120611597
noncomputable def c3389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0fc3e33c8ff2f3f8cfd3ff43fc00c00fc0304332
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  decide +kernel
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 184611597
noncomputable def c3390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcfefff8ff20cc8cf2f0f83fd03f4cfd03040300fc03fc0f04ffd
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3390t⟩
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  decide +kernel
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 248611597
noncomputable def c3391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ffbffe03f8ff2f0fbcfe0cc8cfd3ff40c100c03fc0f04cf2
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  decide +kernel
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 440611597
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c3fcf8ff2f0fbcfe0cc8cfd3ff43fc00c03300304cf2
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 568611597
noncomputable def c3393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c33fcbc3ef3f8ffd0cc80c100c03fc33f4cf2
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3393t⟩
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  decide +kernel
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 632611597
noncomputable def c3394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303f3fbc3efcfbffe33c8ffd0cc80c100c03fc33f4ff2
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3394t⟩
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  decide +kernel
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 824611597
noncomputable def c3395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f33fcbc3ef3f8ffd0cc80c100c03fc33f4cf2
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3395t⟩
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  decide +kernel
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 888611597
noncomputable def c3396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c03f00ff03c1
noncomputable def c3396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe33c8ff2f0fbcfe
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  decide +kernel
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 1080611597
noncomputable def c3397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f0f8cf23fcbcfe3ff43c133f43fc00c03f00304332
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  decide +kernel
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 1144611597
noncomputable def c3398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e33c8ff2f3f8cfd3ff40c100c03fc0f04332
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3398t⟩
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  decide +kernel
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 1208611597
noncomputable def c3399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd3ff40c100c03f00ff03c1
noncomputable def c3399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe0fc8ff2f0fbcfe
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tl.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tr.values = true := by
  decide +kernel
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 1272611597
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f33fcbc3ef3f8ffd0cc80c100c03fc33f4cf2
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 1336635237
noncomputable def c3401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cc8cf2f0f80c100c000c0330cfd
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3401t⟩
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  decide +kernel
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 1336635277
noncomputable def c3402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c803ef0f8cfd00c00cc0304332
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3402t⟩
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  decide +kernel
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 1336635297
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cbc3e003ccfd00c00cc0304332
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 1336635337
noncomputable def c3404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf2f0fbf3e0304cfd00c03300330332
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  decide +kernel
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 1336635357
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830fd3c3f40c3200c043301000c000cc3033000c1
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3f0fbfc3e00f3ff03e0c3c8f0f23c0f80c3e
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 2) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 1336635377
noncomputable def c3406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf2f0f8cfd00c00cc0304332
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3406t⟩
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  decide +kernel
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 1336635437
noncomputable def c3407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33233cbc3e03f00c100c3c3030f0cfd
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3407t⟩
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  decide +kernel
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 1336635457
noncomputable def c3408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03e0cc8cf2f0f80c130f40fc00c003c3004cfd
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3408t⟩
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  decide +kernel
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 1336635497
noncomputable def c3409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c10ff0430c1033f000c103304c3f033fc0c0f0000c0c030333c000fc
noncomputable def c3409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f00f3c300f03cf8ff3e0cc3cf03e00cf830f20f3f403320f3c8f33e
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3409t⟩
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 2) c3409tl.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 2) c3409tr.values = true := by
  decide +kernel
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 2) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 1336635537
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3fbffe3fc833233cbc3e33f40c10f040fc00c03f00ff0ffd
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 1336635557
noncomputable def c3411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83cff0f8cf23fcbcfe3ff43c133f43fc00c00fc0304332
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  decide +kernel
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 3000635217
noncomputable def c3412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0f0ff3e3fcbc3ef3f83320ff4ffd03f40300cc00c133f4cf2
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3412t⟩
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  decide +kernel
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 3640635217
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0fcfc3e33c8ff2f3f8ffd33f43fd0f040300fc00c103f4332
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 3896635217
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83cff3fbc3e03f83fe33c8ffd0cc83c100c00c133f4ff2
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 5240635217
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0cc8cf200c00c133f7c3e
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 5560635217
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0cc8cf200c00c133f7c3e
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 6200635217
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033fffef0fbcfe00cccf23ff43320f0403003c00c133f4ff2
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 7736635217
noncomputable def c3418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f3ff3e3fcbc3ef3f8ffd0cc80c100c033033f4cf2
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3418t⟩
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  decide +kernel
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 9400635217
noncomputable def c3419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccbc320cc80323ff7ffd30c8cfd3cf7f3d03040300cc03010cf7cfd
noncomputable def c3419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccff3fbc3efcf8ff233cbcf2ffcbffe
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3419t⟩
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tl.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tr.values = true := by
  decide +kernel
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 10040635217
noncomputable def c3420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8c32f0cbffdf3f4ffd00cbf3d0cf4f3d03040300fc03010f04cfd
noncomputable def c3420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33fcfef0fbf3e3fcbf3233cbcf2ffcbffe
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3420t⟩
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tl.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tr.values = true := by
  decide +kernel
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 10296635217
noncomputable def c3421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f3cff2f0fbcfe3ff433200c00c133f4cf2
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3421t⟩
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 1) c3421t.values = true := by
  decide +kernel
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 11640635217
noncomputable def c3422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff8303f0f8cf23fcbcfe3ff43c133f43f000c00f00304332
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  decide +kernel
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 11960635217
noncomputable def c3423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3fcfef0fbf3efff833233c8cfd00c00c13ff4ff2
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  decide +kernel
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 12600635217
noncomputable def c3424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff8333fcf8ff2f0fbcfe0cc8cfd3ff40c100c00f00f04cf2
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  decide +kernel
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 14136635237
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c304cfdf3f7ccc00c300c33300c1
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf23ccbf3233cbc3e
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 14136635277
noncomputable def c3426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e0ffc33ec0fbc3eccf8cfd0cc80c100c0ccc3304cf2
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  decide +kernel
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 14136635337
noncomputable def c3427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf2f0fbf3e0304cfd00c030c3330332
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  decide +kernel
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 14136635377
noncomputable def c3428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3e0cfbf3e33f433200c0ccc0304cf2
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  decide +kernel
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 14136635437
noncomputable def c3429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0f833233c83ff33f7cfc0307c3c00c3c3033f3cfd
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3429t⟩
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  decide +kernel
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 14136635457
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03ff00cc830f23c0f800c13c0f430fc000c0f03cfc00430fd
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 14136635477
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf2f0f8cfd00c0cfc0304332
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 14136635497
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccf2f0f83fff3f40c133f4cfc00c3c30f3f0332
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 14136635537
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffcfefff8ff20cc8cf2f0f8cfd03043c10ff00300fc0cfc3ff0ffd
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 14136635577
noncomputable def c3434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ffbffef0f8cf23fcbcfe3ff43c133f4ffc00c0cfc0304332
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  decide +kernel
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 14136635597
noncomputable def c3435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf2f0f8cfd00c0cfc0304332
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  decide +kernel
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 15416635217
noncomputable def c3436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff33cbc3e33f40300304332
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  decide +kernel
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 17080635217
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ffd0cc8cfd00c033003043fd
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfef0fbf3e33f8ffe
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 17720635217
noncomputable def c3438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fd3ff43c100c03f00304cfd
noncomputable def c3438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3438t⟩
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tl.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438tr.values = true := by
  decide +kernel
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 18680635217
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 20536635217
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e33c8ff2f3f8cfd3ff40c100c03f00f04332
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 21816635217
noncomputable def c3441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83ff3fcbc3ef3f8ffd0cc83c100c00c133f4cf2
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  decide +kernel
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 23480635217
noncomputable def c3442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff433233c8cfd00c033003043fd
noncomputable def c3442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfef0fbf3e33f8ffe
noncomputable def c3442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3442tl c3442tr
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442tl_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tl.values = true := by
  decide +kernel
theorem c3442tr_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442tr.values = true := by
  decide +kernel
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3442tl c3442tr (by decide +kernel) c3442tl_closed c3442tr_closed
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
