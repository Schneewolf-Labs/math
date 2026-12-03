import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def c329M : Machine 4 := unpackMachine4 14831665207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16111665207
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f70c13307cc1c007c010003c0000040c1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfe30ccc3f03fb0fec0c803ec0f8cfe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 17391665207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3ef3f4032f0c8c3df0f40010003c000304cfd
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f3ffbffe33fbcfe0ff8c33
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 18671665207
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3ff3f80fe33f8c3300c8c3df0f40010003c00030403e
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 22511665207
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4c3d03f40c10003c0000043c1
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0fc803e03f8c33
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 23791665207
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4591673207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c803e30cc0c10003c000004c3d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 16111673207
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c803e30cc0c10003c000004c3d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17391673207
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc3ef0fbc3300c8c3df0f40010003c00030403e
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 18671673207
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fcc33f0cfc3f00c8c3df0f40010003c00030403e
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 23791673207
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3303f83fe30fc3f230f40320304000f0000010f0403e
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 21359553207
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc370c10c3730d00070010000cc0f3000c1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3303cf0f300f8c3ef334032f0c8c33
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 879569247
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f80c1000030c0004ccd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 879569287
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304f0c000030ccc33f0c
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc03ef334032f0c8c3e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 879569327
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf032030c83fcd0f33433cd000c8000100304030c000000c0003c3030cd
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0ccf3f23ffc8f0f23ccc8ff323f3c8003e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 879569347
noncomputable def c344tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d38da96a4c74e366da932338d9b6a4c001d6a5a93233880f6a4c0000000040000700f6a4c74e203da93000759b6a4c
noncomputable def c344tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b51ce400036cd73900014b35ce67198007b2500000008804000000b71103a6001ec940001ecd739
noncomputable def c344tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420443277900) c344tlll c344tllr
noncomputable def c344tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a67b52d140e9d2cdb459c674b36d140e9b6cdb4500014b51ce40e99ecdb459c667b36d16719b6cdb45
noncomputable def c344tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e2000267a33480003820008000162a719d2d4b4503a6db52d16719b6d4b4503a74b52d15d348000382
noncomputable def c344tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937025349) c344tlrl c344tlrr
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57493305) c344tll c344tlr
noncomputable def c344trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6a5a6d9d38d9b69b68ce366da6da33880f69b6001c00026b800700f69b674e203da6d800759b69b6
noncomputable def c344trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d6a59b49d38d9b66d28ce366d9b4a33880f66d28ce36a5a6d800700f66d274e203d9b4800759b66d2
noncomputable def c344trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008126417334) c344trll c344trlr
noncomputable def c344trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3a6db3636c0e99ecd8db9c667b3636c0e980078db8ce36a59b480e980004839c66000120e71980078db
noncomputable def c344trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c674b5236e719b6d48db03a74b5236e7199ed48db03a74b3636e719d2cd8db03a67b5236c0e9b6d48db
noncomputable def c344trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686962161883) c344trrl c344trrr
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008126416594) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acdb00f6a5a8db50f6a52cd6d9a7b340038000), (unpackWindows 6 3 5 0x271981d38ce2e9c40070000), c344t⟩
theorem c344tlll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlll.values = true := by
  decide +kernel
theorem c344tllr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tllr.values = true := by
  decide +kernel
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420443277900) c344tlll c344tllr (by decide +kernel) c344tlll_closed c344tllr_closed
theorem c344tlrl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlrl.values = true := by
  decide +kernel
theorem c344tlrr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlrr.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937025349) c344tlrl c344tlrr (by decide +kernel) c344tlrl_closed c344tlrr_closed
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57493305) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trll.values = true := by
  decide +kernel
theorem c344trlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trlr.values = true := by
  decide +kernel
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008126417334) c344trll c344trlr (by decide +kernel) c344trll_closed c344trlr_closed
theorem c344trrl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trrl.values = true := by
  decide +kernel
theorem c344trrr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trrr.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686962161883) c344trrl c344trrr (by decide +kernel) c344trrl_closed c344trrr_closed
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008126416594) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 879569367
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c80c320cf343fcd000c800c10c3340f0c00000030c000043ccd
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f33030f830330f0ccf3f23ffc8f0f23ccc8ff323f3c8003e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 879569427
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff343ccd0cf340f0d00304030d0c3340f3c0ff00033c0f30000000300030c00cf000001
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f330f0cc3333030f8fff2000f830333f3c8ff323c3c8fc323c0c80c323ccc8f3f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 879569447
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33f0c8ccd00c803ec307001030733c000033c0004cc1
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 879569487
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc3ef0c803e30cfccd0304ccdfcf00000cf0f3c0004032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 879569547
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3340ccd0f334f0cd0330430cdfc3340c01fccf000010ccf0000000c00033c3ccf000c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cff0f30f3cff033fccf830330c3cc033e3c0fbf03e00cc800323c0cbf032000f8f33e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 879577207
noncomputable def c350tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ed463100007b3d8c40003ecf63100014b3d8c40c98007b250000000040000000022010000002d8467198007b25
noncomputable def c350tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3267b52d140c9d2cfb459c674b3ed140c9becfb4500014b518c40c99ecfb459c667b3ed16719becfb45
noncomputable def c350tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65881649) c350tlll c350tllr
noncomputable def c350tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1967da93593880f6a4d8ce203da936719d2d4b450326fb52d16719bed4b4503274b52d1400600f6a4d
noncomputable def c350tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x64e2000267a33480003820008000162a338da96a4d8ce367da9340065a96a4d64e36a5a9359348000382
noncomputable def c350tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733247855181) c350tlrl c350tlrr
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686937025349) c350tll c350tlr
noncomputable def c350trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196a5a6f9938d9f69be8ce367da6fa33880f69be001800026b800600f69be64e203da6f800659f69be
noncomputable def c350trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196a59f49938d9f67d28ce367d9f4a33880f67d28ce36a5a6f800600f67d264e203d9f4800659f67d2
noncomputable def c350trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733248510398) c350trll c350trlr
noncomputable def c350trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x326fb3e36c0c99ecf8db9c667b3e36c0c980078db8ce36a59f480c980004839c66000120e71980078db
noncomputable def c350trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c674b5236e719bed48db03274b5236e7199ed48db03274b3e36e719d2cf8db03267b5236c0c9bed48db
noncomputable def c350trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686970558683) c350trrl c350trrr
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1733248509906) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420348291486) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb00f6a5a8fb50f6a52cf7d9e7b3c0038000), (unpackWindows 6 3 5 0x271981938ce2c9c40060000), c350t⟩
theorem c350tlll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlll.values = true := by
  decide +kernel
theorem c350tllr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tllr.values = true := by
  decide +kernel
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65881649) c350tlll c350tllr (by decide +kernel) c350tlll_closed c350tllr_closed
theorem c350tlrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrl.values = true := by
  decide +kernel
theorem c350tlrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlrr.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733247855181) c350tlrl c350tlrr (by decide +kernel) c350tlrl_closed c350tlrr_closed
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686937025349) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trll.values = true := by
  decide +kernel
theorem c350trlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trlr.values = true := by
  decide +kernel
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733248510398) c350trll c350trlr (by decide +kernel) c350trll_closed c350trlr_closed
theorem c350trrl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrl.values = true := by
  decide +kernel
theorem c350trrr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trrr.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686970558683) c350trrl c350trrr (by decide +kernel) c350trrl_closed c350trrr_closed
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1733248509906) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420348291486) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 879585207
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc03e00cbc32333400000040c1f337c3e
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 2159593207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1cc040c1c30700130040c000030000004301
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f03f8c33303c0f200fb0323334032f0cb03e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8559593207
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc323ccc8f0320ff340032030c830cd0f3340001000000c000030433cd
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0f0cc33330fccc003e030f8f3f23c3c8fcf23ffc83033
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 879649227
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd00cbc320f30001000000c03300c1
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 879649427
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc0003c0030f0cfc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f8cfd0304c3df0f7cfd
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 879649447
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300cbc3200f80c100003fc0004cfd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1071521327
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c800103040cc00003000f30332
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2351521347
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c0040cc0003000c330c01
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0f80fec3f80f2c3c8032cf04fc1c0c803e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3631521347
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100000ccc330301
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3303cb0f2cf04fc100c803e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4911521347
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c13c040c1c3070010c070cc00000cc0007301
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f03e03fb0fe03cb0f23f04032c0c803e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 16431521347
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc10304f01fc070c10c07001f0070cc00000cc0007301
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330fc0fe00fb03ec3fb03203cbfc1cf04fc100cb0f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1071521367
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc0c100c83cc00000cc0004332
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 2351521387
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4c0cc03330cccc03300ccc000000c0003030000cc
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0730c100f0433c1ccc0400c1cc00403010cc0430c1
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f8c03e003f8c0fe033c8ccf2300c800f2303c8003e
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33330c0cf303300ccf3333
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4911521387
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc04cccc00004c0cc000000cc0003300ccc
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c80032300c833c10c30730c100f0733c1
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f8c0fe033f8c03e033c8ccf2000f800fe
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f3333cc0cc03330cccc300f
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 16431521387
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d36b691e6c74f6a6b5ada64001d301e91e6c74f6a3b5ada6474f6a01dada6403aea3b5ada6403aea6b5ada6403aea000eda640000e6b691e5c74f6a00007a640000e00007a4c00000000001000000001e9110000000a47911000000e3b691e5c03aea01dada64
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x74f6a00000c9e0000401e9148a00004a479148a03a7b6b69157103a7b3b691571001d76b691571000040000048a001d701e91571000008f22971103a7b000075510000000009711000003d222201000008f222201000003d229711001d73b691571
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 8705) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1d76b5b48ab001d73b5b48ab03a7b3b5b48ab03a7b000f48ab001d3000003839ed5900000383001d701db48ab03aea6b5b4cc603aea3b5b4cc674f6a3b5b4cc603aea01db4cc60000e01e919a60000ea47919a603aea000f4cc674f6a01db4cc674f6a6b5b4cc6
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x9ed596b5ad6d39ed593b5ad6d375d596b5ad6d39ed5901dad6d39ed59000ed6d375d5901dad6d375d593b5ad6d375d59000076d30000e3d23cbcf0000e6d23cbcf001d3000f4dc700000000f48bb000006d23c8bb001d36d23cdc775d59000ed6d3
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64301756532907) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60129544614) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6d23c6b5b43b5b401db4000f4a47916b6913b69101e916b5ad3b5ad01dad000ed0000700000), (unpackWindows 7 4 5 0x3a7b001d7001d30000e74f6a03aea00000), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 8705) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 3) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64301756532907) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 3) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60129544614) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 18991521387
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00000c00333ccc
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc803e0cf833203043c100c80f2
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1071585427
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc0d00c803e03f00010003c0030f00c1
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1071649427
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3d00c803e03f00010003c0030f00c1
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15151521527
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc3fff0f3fc00ff033fc03ff000fc0c3f00fc00000003c03c0f0f0fc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303300ff80ffe0c3fc03f203fc80fc103c0400c1000c8003e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 17711521527
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4275cd72d000000f5740042603d72d16d5d735cb49b575cd72d2136e6b9aac5b5603d72d21369eb9aac00000000401ab69eb9aac6adb9ae6ab26d580f5cb4
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ea981100019aa60440001eae20100019ab880400000098116ada001eb721368007adc0020001eb300081eb9acc00219ae6b300000002201
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91445056) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab6d7355e684db5cd579800257354ba6ada03d579a13680f55e6002003d669800857359a66ada0002e7a1368000b9e0020000269800200f54ba
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26d5e6b96d704279ae5b5e6d59eb96d704267ae5b5d6d5e6b96d79b56001db5c10980076d75b6e0000e0e6db80003835b56001db5d6d59eb96d7
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71269614467) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x335c9eb9ae6a03d40038000), (unpackWindows 7 3 5 0x84c008426d6adb36ad6d58000), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91445056) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71269614467) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 18991521527
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100c8301fff00010307cfc0ff00fc00003c033f0ffc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0fe0fc803e0ff8c3f
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 2351521547
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c3f0001000300003f3001
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803ecf04fc100cb03e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 3631521547
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03e3f0403203f83c103070c1000400003f30fcc0073c1
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 4911521547
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c1330400100000fcc3f3001
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03e3f04032c0cb03e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 16431521547
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc1000700100000fcc3f3c01
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c33c0c803e3f07fc100cb03e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 17711521567
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf80fc1000c803f2fc3f000010000000fc3c3f000c1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff0330c3fcf0ff3cffbf3fefc0f803fe0cff83033
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 18991521567
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f83c100c83f2f3f000100000fc33f00c1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 2351521587
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04003203c04cffc0000400c130ff0c0fc00ff0c03c000000fc0003f00ffc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c3ff30cfcc0ff30c33c30330c3cc03fe03fc8003e03ff803f3
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4911521587
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc133ff0000103c04c0fc000000fc0003f00ffc
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe03fc8003e300f8c032cc3040fc1000c803f2
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcc33f3ccfcc303330ff80ffe33ffb3033
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcffcf300f0c33c33cf
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15151521587
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04fffc000040f01003f0f0fc000000fc03c0f0f3fc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff00ff80ffe00fc80ff2000f83033
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 18991521587
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f203043c100cbcfc00040fc00003c033f0301
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc3303f83fef0cfc3f
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1135569207
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3300c80cd0f3400100003000304332
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 2415577207
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf070c13c040c13304c010c040010003000c007301
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0f80fec3f80f2c3c803203370cdc0c803e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 15215577207
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03f8c3303c80cd00c803e00340c10f040010003c000c04c0d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1135585207
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc3cd00c80c100000010334332
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1135593207
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330cc83cd00c80c10000001033403e
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 3695649207
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fdcf04fc103070c10f0703d
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f200f833e03cb0f2cff40320cc83f2
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3ccccf30ffb3fe30ccff3
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 4975649207
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f0100070010c043c0cf030c000000c03300fc0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fdcf04fc1c304cc10f0433d
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3f200fb03e03cb0f2c0c8332ccc83f2
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f30ccf33c3f83fecff8cf3
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 6255649207
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 2415657207
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c004c01000300000040c1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c0c803e03f70fd00cb03e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15215657207
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 6319569207
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc803e0fcb0f233cb3f2cccb0320ccb3cdc0343cd00c80f2
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 6319649207
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff233c80f2c3c83f200c83fdcff433dcf04fc1ccf4332
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf33ccc333cccc0f3c0cf3fe00cf0fe0cf80fe0ff8c33
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 15279585207
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c0d0003c000004032
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 15279593207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc3300fc0fe03c803e00ccc0d0f0400d00040003003c000304032
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 15279657207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c803e03f83c130f40010003c0003040fd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 15279665207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330304c3d0003c000004032
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2543521527
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1c00403c00040c00003000c300c01
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cc0fec3f8c0f00f80f2c3c8032cf04fc1c0cb03e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2543521567
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f07001300403c000300000040c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0fe30ccc0f00fb03ec0c80f2c3c80fe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3823649207
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c3070010c070c000000c00007301
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0fe30ccc0fc3c803e00f403203c80fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8943521207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f80320cc80010000300030433e
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15343521527
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffc3cff003fc0cff00ffc0c3f0f03c003f00fc00000003c00c0f0f0fc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff003fc0ffe0c0cc30ff000f803f203fc80fc103c0400c1000c803fe
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21743521467
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf80f20fc83c10c040c100cbffc0ff0ffc33f00000f000fcf3f0001
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff30ffc3f33fcc333ffbffef3fbc3e03f8cfe0ffbc33
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 127665427
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040fc000403c0000c00f000c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe030c0f200f4c3d00c803e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 127569467
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c1033433c000030000f0001
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8cf230c83323cc8ff2
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 127585467
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf8cf20cc8f323fc803203343cd000400000f033c0304c32
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 767585287
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334c00d003040cc100334330cccc30300c000033000cc0300001
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f300cf8c033303cc3332ccccb3032000c8303200cc8003e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 767657287
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03ec0f403200fb033
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 767673287
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010307c0c0000c003030001
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c0f403200f80f3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 767585427
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303403200f80010003c0030f00c1
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 767569467
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c133343cd0cf0f3c000030030f0001
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfff200f833e33cbcf2f0c8332fcc8ff2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 767577467
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3430d33340010000c3c3cf00c1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cfbcf2f0c8332fccbff2
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 767585467
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc03e0cfbcf20ccbf32ffc80323334fcd000400030f0f3c0307c32
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 15039585207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c803e03cc0c10003c000004c0d
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 21439521387
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf83f200f83320f0403203c83013f30001333000003000cc0f300c1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fc3f33fcc0f30ff833333cfc3f
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part016
