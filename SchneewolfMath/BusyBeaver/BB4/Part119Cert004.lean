import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c243M : Machine 4 := unpackMachine4 810633297
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc004c00cf0030000c000c03030cc0c3000c
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400cdc0334f0c1c030430c1cc307f0c1
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c243tll c243tlr
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccfc333c0cccc3330cccf0033f00f80033000f8c0020c00b3002300f80333
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1066633297
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd0c00803c10fc3000c100f343ff00003030f0000c000f0033c0300c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3000ccc03303ccc3f3e003f8003e3cf08ffc20c0f80cfe
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1194561297
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308c023c0830c00c033000300c1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc33e0f08fc200f8033
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 746609397
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80333308c023c0803e030400c0c3033000c0c303cc00cd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 746617397
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc03e0cf80c23008f0233080c10c303013cc003030c033000300cd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 746625397
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf803333083023c0803e033430c0304f3000c0c300030c02
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 746657397
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300803ef3f40fd33f700230f7c010307c3000c0c300033c3d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 746705397
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc03e0cf83c23c08cc23f080fd0c300c13cc003030c03300030c02
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 810569397
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002300803e30040c100c0c3000300cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 810577397
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e00cf00203340023008c01030400c00c0c30000400d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 810585397
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002300803e30040c100c0c3000300cd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 810609397
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c30c013c04f3000c0c300cc000c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330803e0cf8f02c008c02cc0b0c2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 810617397
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c010c04f013cc000c00c0c300cc030c
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc200f833e3c080c2c008c02cc0b0c2
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 810625397
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3004f01030400c00c0c303cc030c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330803e0cf8f023008302cc0b0c2
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 810657397
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0200fbcfd03f4cfdc008c3df0040c1003003030c3c303007c3d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 810705397
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc008c013c040c13cc000c00c0c300cc030c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc200f833e33083c2cc08f02c30b3c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2346561397
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3626561397
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e0f04001030400c00c00f03030002
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 4906561397
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f30fbc0200f80fe00080c10f0400c00c00f03030c02
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 6186561397
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 8746561397
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 10026561397
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e0f04001030400c00c00f03030002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 11306561397
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f30fbc0200f80fe00080c10f0400c00c00f03030c02
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 12586561397
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 17706561397
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 18986561397
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008f0203043c1300830c3c3000c00c00f030300cc
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03f00ccc330ccc33e3cf803e330bcc230f80fe
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 21546561397
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22826561397
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f80c10f0400c00c00f03030c02
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 24106561397
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008f0c03043c10030c0c00c033003c030c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc33e3cf80fef30803efc080c23308c3e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 25386561397
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f8c02f008c3e0304c0cf0303f000c00f000303c1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fcfffe0ff8ffe00ccc3f
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1194561397
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80330308cc200f80c1300800c00c03300c30f02
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 170633437
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0200f80c100c0c3000f00cd
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 234633437
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0803e0cf8cc23008f0203083c2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 426633437
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03e0cf8cc20f34c023c08fc2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 490633437
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33433c00040c133c0ff000c0c303cc003c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0803e0cf8f020008c020c08cc2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 554633437
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00f033c0304cf000c0c303cc0ff0
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03e0cf8cc20008c023c08fc2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 810633437
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c0c3000f00c1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf03ec334c0200f8333
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1130633437
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf0cf000c0c303cc0ff0
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc03e0cf8cc20f34c023c08fc2
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1194633437
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f0803e0cf80c20f34c023c08cc2
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 426713437
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e0cf8cc20ff4c023c08fc2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 490713437
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30403c0cf03013cc0cf000c0c300cc0ff0
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc200f833e0308cc20ff4c023c083c2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 554713437
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f033c0304cf000c0c303cc0ff0
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c03e0cf8cc230083023c08fc2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1194713437
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc003c0cf0f3000c0c300cc0cf0
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0803e0cf8cc20ff4c023c083c2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 170633457
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f002300803e30040c100c0c3000f00cd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 234633457
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdc304cc13c0733c30040c1c0f0f3000f033000c0c30ccc033c
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03ccfb03e0cf830333080c2c30b302c008c023c0803e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 426633457
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040cd0304c013c070c10cf003cc0f0c3000c30303cc333c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f33ec0f833e0c0f0c2330b302c008c023c0803e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 490633457
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c0f033cccf0f3000c303030c003c
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc0370c13004f010304cc1
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e3c0b0c23308302000b002300b302
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0030cfb33e000cc03
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 554633457
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040cd0304c013c070c10cf003cc0f0c3000c30303cc333c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03ccfb03e0cf83033308f02c308c02000b002cc0803e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 618633457
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd0f004330100304003c030f03c30000c030300ccc03001
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0303000f80c3e0000c3302303083c020c008cc0230c08ccc2
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 746633457
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0ccf00203343cd300803c3004cf000c0c303fc00c1
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 810633457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c10033430c1cc00400c13c304c03cf00f33030000c03030000f03001
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccc003e300f83002f0334c002cc00bc03e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 874633457
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3c03c00cf0003c000c03030cc0c0c03c
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30430c13c30730013ccf3f33c0c00400c1
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c294tll c294tlr
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcccf33333cccc0333300fbc03e0cccff0c20c308f0c20c008c0cdf0334c002cc008003e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1130633457
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc103340c13004f01c30703c0cf0f3000c0c3000f333c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf33ec0f833e0ccf0c2330b302c008c023c0803e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1194633457
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30013ccf3f33c0ccf0c33cf0cf3333cf00f0003c300f33030000c0303000cc0033c
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3002f0334c00200334fcc1ff304c0cd0f307f0c10330730c10030430c13c3073cc1
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33e00cf8c33e300fbfcc2000fbc03ecf3080cc20f308f0c20c30b30c2fc308fcc2
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f333cccccf33300cccfcfeff3f833330f3f8ccfef33fbf33ecccf8f33e033fb3cfe
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1258633457
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc03330c008003e033cc00c100334003c000c030300c004c002
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 170713457
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002300803e30040c100c0c3000f00fd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 554713457
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400fd0c0043c010fc043f30000f00c30000c030300f0c00c3c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e00f0c3f0230f08003e0f0080f0230008300233008cf02
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 618713457
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f40cfd0f0043f0100304003c030f03c30000c030300fcc03001
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c03c3030f800030300c3f0230f083c020c008cc0233c08003e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1258713457
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf002300803e30040c100c0c3000f00fd
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 170561497
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300cc02330400200fb001030403c00c3030c0f30c1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 234633497
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300203370cdc30733c0304cc1c0f0f3000f033000c0c30ccc033c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc30c0f33e300f303c0f8cc200f80c2cc08f02c30833e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 490713497
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02030403d0cf433c00c033000f0301
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03030c33e0308cc200f8c03
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21098561497
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc0300fc0fe00f8c3e300cc0203043c130f003003c003c03f3c02
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23658561497
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc300fcc0300f833e3c0c0c23008f020cf00300cc003c0304cc2
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 746609497
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc03ef334c0230cc0c13cf3f3cf0f0030f0c003c0cf0ccd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 746617497
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3400c100c340c3c3ffc0003c03004fcf03fcc0f0f03f0c000303c0c00c303ccc0f3f0
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330f0cc3333030f83f02000f830330cc083c0200c083fcd0f33433cd0c0080f02
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 746625497
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f3c0304ccdf0f033c00c3c3000f0f3c
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf30cf8f3e330bcc200fbf3e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 746697497
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7c3c030403c00c3c3030f03c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3ef00803ef0fbcfe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 746705497
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020304cfdf3f4c3c00c3c3000f3c3c
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cfcfe00fbc3e33f83fe
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3626561497
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30ccc02330400200f80c1c3f3001c0f0030c0c003c03f30c1
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 12586561497
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233f00c10f04c3c00c00f000f00fc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc00f303c03300f8c3e03f8c33
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 25386561497
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0fbc020f04c0200fbcfc03f0cfc30f00300fc003cf0f00c1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccc33f0ccffef3f83fefff8c3f
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 1130633497
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c083cd30080c100c003c0cf00cd
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333ccc333f0803e0cf8333
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 8938561497
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c023c0833c00c033000f00c1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 10218561497
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308c023c080c20cf030100c033000f00c1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3033cc333f0803e0cf8f33
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 11498561497
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33083023c080c100c003c0cf0c02
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300f833e30cccf3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21738561497
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30080c10f07c023ff3c3c0ff003c00c03f030f3ffc
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0cc0fff3fcffefffbcfe03f8cfe0ff8c33
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 24298561497
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23008f02330833c00c033000f00c1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3300f833e30cccf3
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 42561537
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f03f000c00f000f00fc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8c3ef0fbc020f04c0200f80fe
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 42561577
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0cf8f020308cc20cf00c100c033000f0c02
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 170657597
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c01030403c00c0c30f0c0c01
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0200fbcfdf0f40fd33f7002
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 170673597
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c1330703c00c303000f3001
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f03e0008c0200f8c03
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 170705597
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c33308f02030803e0cf40c100f403c00c03300cf0c02
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 20778561597
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef00803e0f07ffc0304c020ff0c3cf0f03f000c00f000f0ffc
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc03f03ffcff030cffefffbcfe03f8cfe0ff83c3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 23338561597
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf8cc200f80c33c080c1300803c00c03300cf00c2
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 426561597
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030cf02330803e0cf00c100c033000f0c02
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 490561597
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030ccc23c080c200f8301030403c00c03300cf0c02
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 554561597
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030cf02330803e0304c0200c003c0cf0302
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 8426561597
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f8f02330833e030433c3cf003c00c033030f0c02
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 9706561597
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e03cccc23c080c200f80c13cf030130f00300cc003c0cf0c02
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 10986561597
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f8f02330833e3008f3c0304c3c00c003c0cf0302
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 21226561597
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef00803e0f07ffc0304c020ff3c3c33f003c00c03f030f0ffc
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 22506561597
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 23786561597
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc33e03ccfc233083c200f8c023cf00c130f00300cc003c0cf0f02
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 810569597
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330703c00c303000f00c1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf03ef034c0200f80f3
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 810577597
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3001
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc03ef034002300b03e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 810585597
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf002300803e0304c0d00c0c3000f00cd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 810657597
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3300803ef3f40fd33f700230f7c010307c3000c0c3000f3c3d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 8554561597
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cf00c13008c3c00c033000f033c
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03efc08cc2f308c3e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 9834561597
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0083010304c0230f033c00c033000f0f3c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e3cf80f3f30803efc080c23308c3e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 11114561597
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020304c02f00833c00c003c30f0f3c
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03efc08cc2f308c3e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 21354561597
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30080c10f07c023ff3c3c0ff003c00c03f030f3ffc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 22634561597
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 23914561597
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc080c1300bc0230f033c00c033000f0f3c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33e3cf80f3ff0803ef3083c23f08c3e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 3498561597
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3001
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3300803ec0fb0f3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 23978561597
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc2300bc023c0833c3cf003c00c033030f00c1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff03f80f330fcc3e0cfbfc20f08fc200f8f3e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 2346561597
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f00fcc3f303c00c03f000f0c3c
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc0200f83c13ff3ffc0304c02
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fff80f333cc3fe03f8cfef3f8ffe
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcfff3033fccf
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 4906561597
noncomputable def c350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x226a003a2b0899000e8ac92e4003a2b2ab9000e8ac0008001a2900023a378a4000000006000001a2d180000178b46000025e378a4
noncomputable def c350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaae578de2b2ababa378ac226578de2b24b95e378acaae4e8de2b089aba378acaaea003a2b08993a378ac92e4e8de2b24baba378ac
noncomputable def c350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523964434604) c350tlll c350tllr
noncomputable def c350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1120346ad80021a2d48e000978b5239355800071a0001168c804044800030292eb78de2b2abade378ac0000000c804002000048e
noncomputable def c350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aba800e5c692e4003971aab9000e5c692ea003971889a80065c64c960001ce9725800073a5d560001ce8899000e5c6
noncomputable def c350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18462218934) c350tlrl c350tlrr
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591327885484) c350tll c350tlr
noncomputable def c350trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x92eb78dd71a4b95e375c6aae578dd71889ade375c692eae8dd71aababa375c692e4e8dd71aab93a375c6226ae8dd7188995e375c6
noncomputable def c350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd16935c971bc6b79355c6f1ade5d571bc6b7975581d1ade4c960746b7972581d1ade4d560746b79325c6f1ade
noncomputable def c350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936380028358) c350trll c350trlr
noncomputable def c350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d571bc6f2d325c6f1bcb5c971bc6f2d355c6f1bcb4d560746f2d75581d1bcb01120746f2d32581d1bcb5c960746f2c044c6f1bcb
noncomputable def c350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755c6f19574c971bc655d725c6f19574d571bc655d75581d19574c96074655d72581d19574d56074655c044c6f1957
noncomputable def c350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18389735767) c350trrl c350trrr
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74389139) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590887482822) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1bba378de20744068800ebc5a68b40030000), (unpackWindows 13 3 5 0x557592ea44d6ab949722264baad355ae4b4c9602240020000), c350t⟩
theorem c350tlll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlll.values = true := by
  decide +kernel
theorem c350tllr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tllr.values = true := by
  decide +kernel
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523964434604) c350tlll c350tllr (by decide +kernel) c350tlll_closed c350tllr_closed
theorem c350tlrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrl.values = true := by
  decide +kernel
theorem c350tlrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrr.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18462218934) c350tlrl c350tlrr (by decide +kernel) c350tlrl_closed c350tlrr_closed
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591327885484) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trll.values = true := by
  decide +kernel
theorem c350trlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trlr.values = true := by
  decide +kernel
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936380028358) c350trll c350trlr (by decide +kernel) c350trll_closed c350trlr_closed
theorem c350trrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrl.values = true := by
  decide +kernel
theorem c350trrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrr.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18389735767) c350trrl c350trrr (by decide +kernel) c350trrl_closed c350trrr_closed
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74389139) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590887482822) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 6186561597
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39c48006ae44f2c004f6c39cb0013db04f12001ab9089c8010aac000000006000001aaf1800008001aa9089b0013db0
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x800012380448000302e2720000c093ce027be590001578c804044827be59227809ef9679ce027be59
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd57932278004d3b93ce00134eee738004d3bb9c48000cce4e56000206804480d5cbe4f12000333889c80065d6
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1120856d9f9cb0006657226c004195d36600009c322780356c9d3ce00d5b27e7380356c9d3cb0006657
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3944390592923) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 564851854) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6a801300206abc0030000), (unpackWindows 12 3 5 0xe7389e7089e1139e72c9e5889b73894f1202240020000), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3944390592923) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 564851854) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 8746561597
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3c3c0cf003c00c03300fc0c3c
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf02330bc0203043c13008f02
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3eff0803e30f833e
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fffef3f83fe3ff80f3
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 11306561597
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c03f000f3c3c
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf0233083020f04c02f008f02
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3eff0803e30f833e
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fffef3f83fe3ff80f3
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 12586561597
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30433c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fc2ff0803efc08cc2300bc023c0bcc2
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f03cc00f303cf0f
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 15146561597
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c1300bc0230f3c3c00c03f000f00c1
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 17706561597
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c1300bc0230f3c3c00c03f000f00c1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 18986561597
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3ef0083c1300803ef3f3c3c33f003c00c03f030f00c1
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffc3303ccffef3f83fefffbc3f
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 21546561597
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30080c10f07c023ff3c3c0ff003c00c03f030f3ffc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 24106561597
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f033c3cf003c00c03300fc0c3c
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f308f020f04c02f00bf02
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3eff0803e30f833e
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffffef3f83fe3ff80f3
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 25386561597
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e300bc0230fbc3c030403c00c03f030f03c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 2410561597
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4970561597
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 6250561597
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00ccc3e03f80f3f0083c13008c3c00c003c030403e
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8810561597
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080c10f04c0230f033c00c033000f0f3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f80f300f8c3efc08cc2f30833e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 10090561597
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00830103043c130f033c00c033000f0f3c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c33e3cf80fef30803efc080c23308c3e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 11370561597
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083c1300bc020cf0f3c00c003c30f00c1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f80f300f8c3efc08cc2f30833e
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 12650561597
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c083c1300bc020cf0f3c00c003c30f00c1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0ccc0f330f833e330bcc200f8f3e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 15210561597
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 17770561597
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21610561597
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30080c10f07c023ff3c3c0ff003c00c03f030f3ffc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22890561597
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00f8c3e03f83c13008c3c00c003c0307c02
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 24170561597
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c033000f3c3c
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f308f020f04c02f00bf02
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3eff0803e30f833e
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffffef3f83fe3ff80f3
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 25450561597
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef00803e30f80c10f04c3c00c003cf0f0c02
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1194561597
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc233083c200f80c1300803c00c03300cf0f02
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21226753217
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343c1cf04fc1c3c00c100c0c3003c30c1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc0fec3f8033f00803e03370cd3008c3e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 12586753217
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd0ffc000c100f040cf0000c000f00c3c033f0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c23c008f0c23f3080fcd0cc343f0d00f343002
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333033f80033300cc3f3e000f8303e0ccf800fe
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ccf00f3ccff3303ccccf330fcc00cf
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65474) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65474) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 2346793217
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 3626793217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e30343c1003400100c00f00304002
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4906793217
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e30343c1003400100c00f00304002
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 6186793217
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 8746793217
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 10026793217
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e30343c1003400100c00f00304002
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 11306793217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03f803300f8c02f008c3e30343c1003400100c00f00304002
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 12586793217
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 15146793217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334c02303430d3c340c10f04f3000c0c3003c000d
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f3cf80fe00cc03e30f8cc23c0bf02f30833e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16426793217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03f803300f8c02f008c3e30343c10034c0100c00f00307002
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 17706793217
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21546793217
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 22826793217
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3ef00803e03f800d30340c100c00f00f04c02
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 24106793217
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03f803300fbc020308c3e30343c1003430100c00f00304c02
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 25386793217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f8c02f008c3e30343c100343f000c00f00307c0d
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fcfffe0ff8ffe00ccc3f
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 7722809597
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc0304c3c3cf0cfc3cc0cf000c0c300cc0ff0
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cfc200f833e3008f020cf40fd0ff4cc2
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 20522809597
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17d6cefbbf46f5a04cefd0045cefbbf4011604cefd17d880004d46f6200013517d68133bf46f720002a6004c8000a985f720002a600004efb7900000000060000001337900001bbede4004880004d4
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1160000c097d6800030222fa0056397ade8006cb500080056397ade80158e50008001b2b4000266f20100017dbc805bd6eefbbf40117bbeefd17d6eefbbf40000000c8048be8006cb5
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913088097268) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3adeeefb6deeb7b3bedb788beeefb6deeb7a04cdb79bd68009ece22fa04cdb788becefb6de01160027b380024efb5be0009bbed6fbade80006a6000800016388be80006a6000804cd6f97d68009ece
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22fa002671fade80099c7eb7b7ddf6dfadea677db722fb7ddf6dc00200099c700097ddf6bdbd6df77eee000899df6bc045df77eee5f5a99dfbb9bd6a677eee5f5b7ddfbb88bea677db7
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18696601326) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913005277954) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbee77ddf774cee04cc0048000), (unpackWindows 7 3 5 0x1d6f48beb7ad5f5a022c0020000), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913088097268) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18696601326) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913005277954) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 426833537
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d03043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033ffbcfe0ffbffe03f8c3ef0fbc02f0f4c0200f8cfe
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
