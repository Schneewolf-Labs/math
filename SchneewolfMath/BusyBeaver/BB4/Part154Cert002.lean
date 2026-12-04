import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c256M : Machine 4 := unpackMachine4 25167364777
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10fff0fffcffff3c0fc0cff0303c000c00ff0303f00ffc
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3ce3c33bf0ce0cf38300efc03bf3f20cfc8f3f203fc800ce
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff3fc3cc33f33cfcfc033003cfffce0ff38ffce300ccf0f3
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff30fffc3ff03ffcc0fff03fc003f3ffcffff3f00fc03ff
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 16663052777
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380ff0f343c2303833103c4c3c00c0cf003f000d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 791852777
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff0ff030f0cf000c00f00fc3c3c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383330338cce0f3830d0f343f103c4cf13fc43c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 16664652777
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc30f000c303003c0cf0
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffcfff3cfcf0f00fc33f03fc
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8f0d0f34c0d33c43f13fc430d
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc3ce0338ccef338fce
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 2646436777
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3cd03380030cc40f100c0cf030f000d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 3862756777
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00383cd00080ce03c40310cc4cf000c0c3030f00cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 3864356777
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1ccc4c310cc4f3100c7cf030f3c3000c0c3033c3031
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00f033b0cec03cfcd00c83cdc334ccdcf3400e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 3864516777
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0ce003fc3200c8c3200380cd0cc40f130f003030c0cf000c43cd
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 5206436777
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0ce000c00f0cc40f100c0cf030f03cd
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 15446436777
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ccc4f3103c4c3c00c0cf0f3c0331
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fc0ce0f373cd3f370ce
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 16726436777
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fc3cd30380ce0cc40f100c0cf030f000d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 16918436777
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fc3cd30380ce0cc40f100c0cf030f000d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 17046436777
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fc3cd30380ce0cc40f100c0cf030f000d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 17238436777
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fc3cd30380ce0cc40f100c0cf030f000d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 17558436777
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303fc03330380ce30cc0f10034c3c00c0cf00cc43cd
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 17686436777
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc400d3ff033103c4ff030f0cf000c00f00fc0cfc
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc03303cc3f333383ce0f34c0e0338fce
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 17750436777
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fc3cd30380ce0cc40f100c0cf030f000d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 17878436777
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0c34c3c00c0cf03fc0331
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0330338cce3f380f3
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 18326436777
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0cef00cc3f0cc40f100c0cf030f03cd
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 18966436777
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc30f0cfcf3f33f03fc3cf000c0cf00fc3ff0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d3fc7ff10c370f10fc7f31ccc4f3103c73f1
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f3cf38fceff380cec338fcd0f373cdff343ce
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f0fcf3f3f0fccff
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 215108777
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3ce030c00e0f3430203380f100c43313fc003030c0cf030f00cd
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 791908777
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00313fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00ccfcd0c0830e0334ccd0cc4f3103c43cd
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 216708777
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313cf3ff030f0031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c33b30e033b3cec038fcd0cc8ccd03c40cd0f3430e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 856708777
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc0cef33bfce003bc0e03343cd0ccbf0e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 16918476777
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3003fc00030c03800ce03c0c00f100034303c000c030f000cc403cd
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 8470476777
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c31fcf3c3c3cf3cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3f380ce33380330f3430d3334cf13cc40f13fc4fcd
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 21270476777
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc00f000c3c30fcc0cf0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4ffcfff0cfcf0f0f3cfcf3cfc
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c282tll c282tlr
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0330ccc3ce0338cce3f383cd0c34ccd0fc4f3103c4cf13fc4fcd
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 854636777
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33833333080f10f34fc2cff0c3cc3f0ff000c0cf0c0f0331
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 854796777
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd00f3400f1f0034c0cd0c0f3c031000c330300c3c00331
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33333cccff33300338f0333c30bf0c20cf0bf033
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 8598476777
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3cd0cc40f130f003033c0ff03cf00ce
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 11158476777
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x255ac1d00000d639a281000000013571500000d63957150000566b1cae800000000032810000000000180000050000048c0000500009ac00000000130281
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9dfe70000038339ce700000383f9ce700000383bfce700000383000070012ad4e00007d638ad4e000f30019ac5d00000000098160000066b1cd1e01e770000cd7e
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3340086301) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7d63959bb01e7766b1cfabffe7700000fb300007001359bb00000e2b583833ceff0000062700000026ae38300000c72ae383000004ab5838301e7700009fab
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3ceff03358ff3000f30012abeb000f3d638abebbfff30000cbeb00007c715a9e3000f300009557000f366b1c557000070255a9e39dfff0019a9e3
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30118612559) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4449719262643075) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x66b1c0019ac715a0255a03358d6395001350000cd638a0012a0000900000), (unpackWindows 13 4 5 0x9dffffceff3ceffffe7701e77bfff3000f39dfe7bfce7f9ce739ce70000700000), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 3) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 3) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 3) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3340086301) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 3) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 3) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 3) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30118612559) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 3) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4449719262643075) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 21398476777
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffc0cc4c3c00c0cf03fc0cfc
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf303383ce0cccff3
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1303148777
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dfcc40f1c3c4331ccc7cf000c0cf030f0f31
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b00f033b0ce333bffd330b3fdfcf43fd3ff7cc2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 20503148777
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc3fd33080ce0cc40f100c0cf030f033d
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21783148777
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec0fccc20cf43fd033833103c4c3c00c0cf0f0f0cf1
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23063148777
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc3fd33080ce0cc40f100c0cf030f033d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1304748777
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc40f133c4c3c00c303033c3c3c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0338ccef338cf23cf7f3d0ff7cf2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 7704748777
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef03c3fd33c80ce0cc40f100c0cf030f033d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 20504748777
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3ff033103c4c3c00c0cf03fc0cfc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3f3bc3ff3fccce33c8ff203383ce
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 23064748777
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0fc3fd33c80ce0cc40f100c0cf030f033d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1302676777
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3fd33080ce30f033100c0cf0c0f00f1
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1303156777
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f31c0f0c3c00c0cf0f3c0331
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0cec03cccf330bcc2cff4ffdfff40ce
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 1303476777
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33080ce0ff433103c40c2ccf0c3c0cf0cf000c0330c0f0f3c
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1303956777
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0c3cc3f0cfc0fc0ff000c00f033c303c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3ce0c3cccf3308fc203c43f10ff40ce
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1305076777
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff30fc33f03fc3fc303c00c0cf00fc0c3c
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0ce0f38ccf33c83f203c43f10ff4ff2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1305236777
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3fd33c80ce30f033100c0cf0c0f00f1
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 1305396777
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3ce333cff20ff4cf20338331c3f33fcc0f003033c0ff030f00f1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 3862676777
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4f310cc7331fcc4c3c30c4cf000c3c30f3c3c31
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf033b0cef03fffdc00b3fdf3f43fd3ff700e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 3862836777
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1ccc7c310cc4f3100c7cf030f3c3000c0c3033c0c31
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc33b00e0338c0ffff73fd3ff7cfdc3f4cfd0ff7002
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3863476777
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c7c310cc4cf000c0c30f0c0c3c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0338c0ff03f00233f7cfd0ff700e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3864276777
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd03c70f13cc4331ccc7f3130c7cf030f3c3000c0c3033c3c31
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c0cec33bc0fc0c8ffdfff43fd33f7cfdcff700e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3864436777
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4f310cc7331fcc4c3c30c4cf000c3c30f3c3c31
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf033b0cef03fffdc0cb3fdf3f43fd3ff700e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3864596777
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cfdfcc73313cc40f1f0c4c3c30c4cf000c3c30f3c0331
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0cec0380cef03f03230c8ffd0ff73fdfff7c32
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 3865076777
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c310cc40f1f3c0c3c00c3c3033c0c31
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033bc0f333f0320ff4ffdfff700e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 5206516777
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f130f033100c0cf0f3c3331
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333c0cecff4ffdfff70ce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 14294516777
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf7c310cc40f130f3c3c00c3c3033c0c31
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcce330fcc3c0380ce33f7cfd0ff4cce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 16918516777
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcc40f1c3c4331ccc7cf000c0cf030f0f31
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc003c00fc03f0380cecff4ffdfff70ce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 17046516777
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fc3fdf0380ce0cc40f100c0cf030f0c3d
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 17110516777
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fc3fdf0380ce0cc40f100c0cf030f0c3d
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 17558516777
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0ff7c0e03380f130f4c3c00c0cf00cc7c3d
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 17686516777
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf433103c4c3d30f0cfc00c0cf03fc0ffc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffcf3ffcccff0f3bfcef0380cef33bc33
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 17814516777
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0380ce0cf4f3d0ff433103c4ff000c0cf030f0c3d
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffcf33fcfff3ff3bc33f3383ce3f38cf3
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 17878516777
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333fc3fdf0380ce0cc40f100c0cf030f0c3d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 20502836777
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0f080fd0ff40ce0cc40fc0ff0ff000c0cf030f00f1
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 20504436777
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffc0cc40f130f0cfc00c0cf03fc03fc
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3ce3ff43f2033bc3f
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 3863188777
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3ce033c00e0ff43c203380f100c43313fc003030c0cf030f00fd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 791988777
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f3cf3f3ffc30f3c3c00c0cf03fc0f3c
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce3338fce0ff40c233c4ff10cf43c2
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 3864788777
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4c3c30c4331f3c0ff000c3c3033c3ff0
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3cecf38ccfc0380ce0ff4ffd0fcb0ce
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 16664788777
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc40f130f4c3c00c0cf03fc0f3c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc0ce0fcbc0efc3bcce
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 4118556777
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033c0ce0ff400e0f380f100c43313fc003030c0cf030f00fd
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 536476777
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f3cf3f3ffc30f3c3c00c0cf03fc0f3c
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccce3f380c30ff433233c4ff10cf40ce
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 4758556777
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4c3c30c4331f3c0ff000c3c3033c3ff0
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3f3ce0fccccf033b0ce0ff4ffdc0383ce
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 25924777
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x302033803030f00f1
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 154252777
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30c080ce03c403030f000d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 154268777
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e000830203380f10034c3c00c0c3000c40cd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 154348777
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c0203f70fd00080f1c3c4c3c00c0c3000c403d
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0ce000f003c038c0ecc08f0200380ce
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 218244777
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300380ce000c00200c0c3c03c4302
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 730244777
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3380f303c403030f0302
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 794252777
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc00f300338030200c3830ce0c03400f10c3c4303c000c0c0303c0f00c02
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 794268777
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d333700230c40f100c3c3030f30f1
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc0cecc08f02c03b0ce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 794348777
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f00800233f7cfdc0080f1c3c4c3c00c3c3030c4c3d
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033033b0cec0cf00e303bf02cc08f02003bc0e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 794388777
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c080ce03c403030f0c3d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 858244777
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c008c020c0b0f100c0c3c03c4002
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc0ce003b00e303b0ce
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 8602244777
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0ce03cc00f03c430200c003c30f00c2
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 21402244777
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08ffc03c43f103f0cfc00c03f030f03fc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f303383ce03ccc3f
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15258244777
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce03cc30200c0c3c03c43c2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 2586756777
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033340302003380c31000c033300c0f000f1
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 794796777
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf0c3c00c0c303cc3c3c
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce333830233c40cd000830e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1306836777
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcfff0f3c30f3c3cfcf0f30c3c0c3000c3030ccc33f0
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0338cce3f380020c08ff103c4cf103f430e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 14106836777
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f40f1fcf003103f7c3cf3c0c3c3cc003030c3c30fcc0f3c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcf3ffcfcc3f333bccef0fff0e0c38f0e30380020c0800ef0380ce
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 15386836777
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400026062817af206c2fa1ebcc352be87af32d4afa0002cb52a987af20001a900028130a9800000000600002800048c000b0d4aa61ebc80006b4
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f5b6177e503d7a95df940f5ea5acc95bd7a96b3240f5b6177e55bd600373040f5b61acc900009855e540006a5579503d600273056f5b61acc9
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111436417) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd86a4f80f5b61a93e7adf0d4b4b8007cb52d2e7adf2d4b4b800781b0d2e7ade06c34b80004b52302000004c0c08000435230200000026058007c352d2e
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eb7c3525df7adf2d4977c007c3525d7001f2d4975deb781b05df03d600361996f5800d8660001a96a4f80f5ea5a93e5bd7a96a4f800781305d7
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577786124606) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577840900069) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6a5a6c352d4a1a901b0026000340048000), (unpackWindows 5 3 5 0x3d6f001eb7ac0f58000), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111436417) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577786124606) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577840900069) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 155140777
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c33c3cf030f0f3000c0c30f0c3f30
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf130f4331fcf0031f0c7f31
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023ff7ffd000bcfdfcf40fd33f43fd
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30338ccef338f0e303bc0e0c3bf0e
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 475140777
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf3c0c3cf0f0f3000c0c30f0c3f30
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40f100c7c31fcc7cf1
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380020c08ffd03f4cfdf3f7ffd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccef33bf0ef03830e3c380ce
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 731140777
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cf030f0f3000c0c30f0c3f30
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40f1fcf3c31fcc7cf1
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380020c08ffd03f4cfdf3f7ffd
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef33bf0ef03830e3c380ce
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 795060777
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c43331cccc7f0f0000c030303c3c0303c
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337000d003c700f10003400cd
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c302f0c080302ccf34f3cdfcf370302
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0cf3c333f0cfcc33030cf0c33330cc3c33
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 795092777
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f31f3f0f3cfcf3ffcf0f3ff030f3f3000c3c30f3c033c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccccce0c380ce3f380020c08ccd33c4ff13f340c2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 795100777
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00313fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc3cd3f343020c340cd0cc4f3103c4ccd
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 795108777
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc30e033800203c4ccd3f34302
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 795132777
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce00cc30e0338cce3ff40023cc40f133f4302
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 795140777
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7cf1f0f7f31f0c4f3103c7f3cf0f0f3cf3c0030f0c3f3030f0c31
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33333bccefc3830e3c380ce3038302003bffdf3f4ffd000bc0e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 795148777
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c313cc40f1f3c0c3c00c3c30fcc0f3c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0e033bcce303bc0e00083020038f0e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 795172777
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f310ff3f3cf3f3ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccccce0c380ce3f380020c08cfd33c4ff13ff43c2
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 795180777
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f3c33f0ffcf3c3ff000c3c30fcc0c3c
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080ce0f383fd03c43f133f4ffd
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 795188777
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0ce0f38ffd03c4cfd0c08c3130f0f3cf3c0030f0c3f30ffc0f31
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 8603044777
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38f0e0038c0ef0380f1000bc3c00c0c3c3cf0302
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc330338ccef33bc33
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 21403044777
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ef03830e00380020c08c0efff3cfc3ff0f3c00c0c3c33f00f1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ff0cc03330ccfce03383ceff38f33
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 795436777
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3c33c0ff000c0c303cc0c3c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0ccc30e0338cce0f3403233c4ff10334332
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 859436777
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3c33c0ff000c0c303cc0c3c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0ccc30e0338cce0cc8cf203343cd00c8ff2
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 3867556777
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331cc0c43331cccc4303c3c0f0f0f0000c0f030fc3c03031
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032300cb33cd3cf37f3cd0c33730cdc03c430f1cc3c433cd
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccbc332ff0c80332c0cc83c32cf0c8cc32030cb0c32f30c8fc32
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cff033c30cecc338c00ff0c3800ce00c3b030e30c3b00ce
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16667556777
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc4f031fc0c43331fc3c0303c000c3f0303c3c0f03c
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032ccf34f3cdfcf37f0cd003c430f13c33433cd
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003bfc3200cc8c00e0f0cb3c323c0cbf032030c8fc32
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc33bc03f303fc00ce00c38c30ef0c3830ce
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1307596777
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf3c3c3cf0cfcffc3cf00fc3f3000c3c3003c0c3c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0f38fce03383320c38cce3f34ff13334cf13cc40f10fc4032
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 2587596777
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c31f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830f333830e03383ce00c8ccd3f343f103c4cf13fc4332
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 3867596777
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf13cc40f1fff3f3cf3f0c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f333830e0338fce03c80320cc8ccd3034f0d3f343f2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 7707596777
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3830f0c380ce3338fcd00c8ff103c4cf13334332
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 10267596777
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3830f0c380ce3338fcd00c8ff103c4cf13334332
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 15387596777
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833f0c380ce3338fcd00c8ff103c4cf13334332
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16667596777
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334fcdf037f0d3337cf13fc40f13cc7f3133c7ff1
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03830effc800e3038cf2f3c833200cbc32fcc8ff2
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff338fcefc380ce333bfce
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 20507596777
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc313ff3ffc33f0f3cfcf3cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f333830e03383ce00c8ccd3f343f103c4cf13fc4332
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 21787596777
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833f0c380ce3338fcd00c8ff103c4cf13334332
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23067596777
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40f1fff3f3cf3f0c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f333830e0338fce0cc8fcd00c8f0d3fc4c0d33340f2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 3867636777
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310c0f0f03ccc0c4f0f0000c0f030fc0c3f0f0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd3c3f7f0fd0cff430fdfccc400f10c3c730fd
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e3f0cbfc3200ccbf032fcff7c0323c0c80c32
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ff00f3c33f30cef0c3800ce0c338f00f
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 7707636777
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4f3cfcf0c31f3c0c3c00c3c30fcc3c3c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cccef03ff0f0cc830e33f4ffd00c80ce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 16667636777
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3f7f0fd0c3c43331003c430fd0c0c4303c3c0f3f030000c0f0303c3c3f031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fcf0ff0c338030e00338f03f3c038000e0c0380c32000cbf03200ccbf00e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 20507636777
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf31fff0c31f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3f38cce0f3bc3f0c380320cc8cfd33c4ff13ff40ce
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1307676777
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c31f3f3f3c03f03fcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0f3c0ce0fc830e3338ffd00c8ff103c4cf133f4332
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 3867676777
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383cf0338cce0f380320cc8cfd33c4ff13ff430e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 7707676777
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc30c7f3cf0f0f3cf3f3cf0ffc033000c3c30fcc0c3c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383cf0c380ce3338ffd00c8ff103c4cf133f4332
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 10267676777
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383cf0c380ce3338ffd00c8ff103c4cf133f4332
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 14107676777
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c31f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0ffccce0c380ce0f38ffd00c8ff103c4cf133f4332
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 15387676777
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383ff0c380ce3338ffd00c8ff103c4cf133f4332
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16667676777
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383ff0c380ce3338ffd00c8ff103c4cf133f4332
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 20507676777
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc313ff3ffc33f0f3cfcf3cfc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383ff333830e03383ce00c8cfd3ff43f103c4cf13fc4332
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21787676777
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c31f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383ff333830e03383ce00c8cfd3ff43f103c4cf13fc4332
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23067676777
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc313cc7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383ff0c380ce33380320cc8cfd33c4ff13ff43f2
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 155852777
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0ce3ccbf32c33b00d0cc80f100c0c3cc3c7332
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 155868777
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cdc0c40f100c0c3030f30f1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f0ce300ccc3fcc800e0ccb3323cc80ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 155892777
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cc3cc340cd0cc8f3c03c433000c0c3030f300d
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 155916777
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb00d03370cdc0c40f100c0c3030f30f1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f3033c0ff03300fc03fcc80cec338303
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 155948777
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c803203f70fdc0c80f1c3c4c3c00c0c30c0c703d
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c338c03f00f00e303bf32ccc8f3200380ce
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 155972777
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f0ffc03c4ff000c0cf00fc0c3c
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3ce330c332c3f43fdcff40ce
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 155996777
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc80ce03c403030f303d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 219844777
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320ccb0f100c0c3c03c7032
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f0cefccb00e0338c03
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2971844777
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800f1303c4ccf100cf0333c000c0303ccc0f3333c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf0c30f30cfcc303338ccce033c800ce3033830c3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 3163844777
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0338cc303c403030f0332
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 731988777
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f13cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33f38c333ccc0ce33383323ff40320c383ce
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 795868777
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbc0d3337ccdf0c40f100c3c3030f30f1
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf0ce30cfc33fccb00e0ccb3323cc80ce
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 795892777
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80ce03c403030f3c0d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 795948777
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4cfdf3f7c3100c3c3030f00f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cfc0e0cc800e30380ce
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 795972777
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc0cefff43320f380f1f0f4cfc00c0c3c3ff3cfd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
