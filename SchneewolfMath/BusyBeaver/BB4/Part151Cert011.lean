import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c913M : Machine 4 := unpackMachine4 4097196677
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f000bc020c0c0f13034c3c00c0c3000c40cd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 4225196677
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc20c0c3020334002f00bf02
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 4353196677
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc20c0c3020334002f00bf02
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 4929196677
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc20ccc3020334002f00bf02
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 4993196677
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333003c0c2f30bfc2f00830203343cd000bf02
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 5057196677
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f13034f0d30f0f3c00c0c303cc0031
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccc0f30fcfcc2f008302fc0bfc2
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 5249196677
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0cdf00800300c40f100c0c3030f0c0d
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 5313196677
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c433103c4ff000c0c3033c0c3c
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0c0c20f34002f0083c2
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 5505196677
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00800303c403030f0c0d
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 5633196677
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0ff020334002f00bcc2
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 5825196677
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333003fc0203343cd00ccc3c03c4cf000c0c303fc0c0d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 5889196677
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30ff00803303cc0f13034c3c00c3c3030c4ccd
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 6209196677
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00803303c403030f0c0d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 6273196677
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc40f13034c3c00c0cf03fc0f3c
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330ccfcc2f00bf02030bfc2
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 7681196677
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00800f03c403030f0c0d
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 9089196677
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cdf00830300c40f100c0c3030f0c0d
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 9345196677
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff308303f008f0d0337f0203c4f3c00c4f3000c0c3030f0c0d
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 9473196677
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc20c0fc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 9729196677
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0f3300c0f0f03c0f0c0fc30000c030303c0c03330
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03430f10f3c4000d030c43c313ccf000310c0c400f1
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0083ccd3c00bf0020033430cd0f034fc0d3cc340ccd
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c000f0c03c3c0fff30800333cc0bf302fc3080333
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 10049196677
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff308333f008f0d0337f0203c4f3c00c4f3000c0c3030f0c0d
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 10113196677
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc2ff08333f00bf023c340cd0f340c2
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 10369196677
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0cd000bc0200c40f100c0c3030f0c0d
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 10433196677
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40310cc4ff000c0c3033c0c3c
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c20c0fc0203343cd00080c2
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 10497196677
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f000bc020c0c0f13034c3c00c0c3000c40cd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 10625196677
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc20c0fc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 10689196677
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc20c0fc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 10753196677
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc20c0fc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 10817196677
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0ff020334002f00bcc2
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 10945196677
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc00f00080cd0f37c0203c4c3c00c4cf000c0c303fc0c0d
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 11073196677
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c340f10034c0d30f0f3c00c0c303cc0031
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc200cc3333c0bf020008c02f008cc2
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 11329196677
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc20ccfc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 11393196677
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc2ff08333f00bf0203343cd00080c2
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 11457196677
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d00c40f13034c3c00c0c303cc0f3c
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccc0f30fcfcc2000bc02fc0bfc2
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 11649196677
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0cdf00800300c40f100c0c3030f0c0d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 11905196677
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00800303c403030f0c0d
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 12033196677
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403103c4c3c00c0c303cc0f3c
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0030c0ff020334002f00bcc2
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 12289196677
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc200cc00ff00bf023c34ccd3f37cc2
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 12609196677
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00803303c403030f0c0d
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 12673196677
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc40f13034c3c00c0cf03fc0f3c
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0330ccfcc2f00bf02030bfc2
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 14209196677
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0337c020c0c0f100c0c3030f0c0d
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 14337196677
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc020c0c0c303c4c0d00c0c3030f00cd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 14465196677
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c03ffc080cdf00bcc23034f3c03c4f3000c0c3030f0f0d
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 14593196677
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc20c0fc020334002fc08c0d00c40f130f003030c0f303cf0f0d
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15169196677
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc03ffc080cdf00bcc23034f3c03c4f3000c0c3030f0f0d
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 15233196677
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3c0cc40f133c0ff000c0c303cc0c3c
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30bfc20ccff0203343cdf0080c2
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15297196677
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034c3c00c0c303cc0f3c
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcffc2f00bf02f308333
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15361196677
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f133c7cf1f0f0c3100c3c3030f3c31
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f3337ccdf008c3f
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 16769196677
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300ffc020334c02000c0f10034c3c00c0c3000c4c0d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 17025196677
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300bc02000c00d00c0c3c03c4c0d
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 17153196677
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10034c0d30f0f3c00c0c303cc0031
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3080030c0cf020008c02f00bf02
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 17409196677
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0c340f130c4f310037ff030f3f3000c3c30f3c0f3c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfffc2f308fc200ccf02fc08c023334fcdf008cc2
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 17729196677
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300bc0200cc00d00c0c3c03c4c0d
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 17793196677
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10034c0d30f0f3c00c0cf03fc0331
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc200cc333fc080c2300bc023c0bcc2
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 17857196677
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f300ffc0200cc0f30034c0d00c0c3c03c4c02
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 18049196677
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf0300fc303f008c03cc0c0cdc3c4c0dc0c403030c0c3c03c70cd
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 18305196677
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc02f00800303c400d00c003c30f0c0d
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 18625196677
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0f00f100c3c3030f0c0d
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff0cccf3f3ccc3f
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 18689196677
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc0d3337ccdf0c40f100c3c3030f0c0d
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff0cccf3f3ccc3f
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 19009196677
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc03f30cff02f3083330334c0d3c34f3c00c0c3c03c7c02
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 20484396677
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f130f3c3c00c303003c00fc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30ffc020fc4c0df034c0e
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 20490796677
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0ff3c0f3f0fcfc3f0f0033c000f0000c3f0303c3c0fcf0
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10c0343f313fcc400f13c0c433310c3f00cfc0f3f0f331
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc230f08c0c2f0308ccc23ff37c0020cf34f3cd0ff34f002
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfcff0e000fc333f0cc38f30e33f0bcfc23c0383f0e
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 20500396677
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0df00bc0e33f00f100c00f030f03f1
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 20503596677
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0df00bc0e33f00f100c00f030f03f1
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 20509996677
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0e3037c02f038cfc03c4c3c00c00f003f03f1
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 20516396677
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0fc4c0df037ffc33f3cfc3ff00f1
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcc2ff08c3eff37c023337ccd3f37f02
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ffcfbcfefff8c3f
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 20519596677
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc230fbc02fc0bcc2f334fcd3c37f0d3337fcd
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f3cfbf3ef3f8c3f
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 20522796677
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc3ef037c02f0f83f1f3f00f103f003003c0c3c33f0c0d
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 20532396677
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0df00bc3e33f00f100c00f030f03f1
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 20535596677
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10fc4f3c00c00f030f0cfc
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff3e00ffcc23337c02fc0bc3e
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 20541996677
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034ffc03c43f130f0cfc00c00f00fc03fc
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fccff0ffcffef0f8cfef3fbffe
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 21761196677
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00803f03c403030f0c0d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23233196677
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc0c20f37c020f0833103c4ff000c0cf030f0c0d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 23297196677
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f13034c3c00c0cf03fc0331
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0c303083c20c0c3c3
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 23425196677
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303433103c4c3c00c0cf03fc0f3c
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc20c0c0c20f37c02fc0bcc2
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 23489196677
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc2ff08303f00bf023c340cd0f340c2
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 23553196677
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc2ff08303f00bf0203343cd00080c2
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 23617196677
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc40f13034c3c00c0cf03fc0f3c
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0030c0fcc2f00bf02030bfc2
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 23745196677
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f0f37c02030833103c4ff000c0cf030f0c0d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 23873196677
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c343cd0034c0d0c34f3c0cc4ff000c0cf030f00f1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33300fcfc2ff080330308cc2f008f02fc0bcc2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 24129196677
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303433103c4c3c00c0cf03fc0f3c
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc20ccc0c20f37c02fc0bcc2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 24193196677
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303433103c4c3c00c0cf03fc0f3c
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc20ccc0c20f37c02fc0bcc2
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 24257196677
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc40f13034c3c00c0cf03fc0f3c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ccc0f30fcfcc2f00bf02030bfc2
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 24385196677
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc02f00800303c400d00c003c30f0c0d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 24449196677
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0030337c020c0c0f10034c3c00c0c3000c4c0d
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 24705196677
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03ff00bf02f3080f13034c3c00c03303cf0f0d
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 24833196677
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d00c40f13034c3c00c0c303cc0f3c
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030ff02000bc020c0bcc2
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 25025196677
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0080f303c403030f0c0d
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 25089196677
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0080f303c403030f0c0d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 25473196677
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc40f13034c3c00c0cf03fc0f3c
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0833303cfcc2f00bf0203083c2
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 24449236677
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f703100c0c3030f00f1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff0cc3f03ff3c3f00bc030f0cfc3
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 532436677
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03f00800e303803d30f4c3c00c003c03c4c02
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 564436677
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230f80f100c0c3c03f0c3d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 25089236677
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c3100c3c3030f00f1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff00bc330fcccff
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1172436677
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc20cf4f3df008f3c03c4c3c00c03300cf0c3d
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf30f38fce3f0bfc2333bc33
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1204436677
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0233f80f100c0c3c0ff0c3d
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 8897236677
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc08cc20cf4f3df008f3c03c4c3c00c03300cf0c3d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3ffccccffccccf33f0bfc2f0cfcf3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 22977236677
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc02f0ccc3d00c0c3c03c43fd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 78052677
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3df008c0ec3f00f100c0c3c03f30f1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 270052677
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00cc3df008c0ec3f00f100c0c3c03f30f1
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 526052677
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038c0230f7c3df0083f1f3f00f103f003003c0c3c33f003d
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 910052677
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc0ef0f7c02f03b0f1f3f00f1c3f003030f00fc33f0c3d
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 1102052677
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0ef0f7cf130f7c0203c4cfcf3f3c3c00c0c3c03f0cf1
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 1166052677
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1033f03cfc003c400fc000c00cf00c0f030fc
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0830c23c3083f3d00cf4333d03cf4f002
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0333cc383f0e3fc38f00e0ff08ffc20c038330e
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfc3f333fcfccf3303cfc0f3333ccc3f3
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 110052677
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbc3df3c4c3df0080f133f3cfcf0f0030c0c0c3c03f0cf1
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 302052677
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00cc3ef0f7c02f0fb0f1f3f00f1c3f003030f00fc33f0c3d
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 430052677
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230f80f100c0c3c03f0c3d
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 494052677
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230f80f100c0c3c03f0c3d
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 558052677
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230f80f100c0c3c03f0c3d
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 878052677
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 942052677
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 1070052677
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 78060677
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1fc3f000f1f03c7303c000c300300c0f030fc
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0033c008f00efc03800fdfcfc4303dcc0f7c0fd
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 142060677
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc70031003c700f10c3f330fc000c030300c0f3f0fc
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ef000fc0fd3c008f00ecc0f400fd3cfc7f3f10c0f700fd
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 206060677
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1f00c400f100fc430fc000c330300c0f3f0fc
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf00efc03b00020c0f400fdf03f4f002
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 270060677
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f13cfc700f100fc703f1cc3f3f0fc000c0303c0c3f000f1
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30003f000cf00efc0380003c03f7c0fd0c0f7303d003f4f002
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 2) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 526060677
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c00fd3c008f00e003c403f1000c0303c0c3f0303d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 718060677
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ccf00efc03bc0fd0c0f400fd3c008f3f1003c403f10c3f00030cc0c0303cfc3f3f3f1
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 910060677
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d00fc4f3f1fcfc7f0fc000c0303c0c3f000f1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033f00cf30333c0ccf00e003f7c0fd3c00bf00e
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 2) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 1166060677
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd033f4303d0ccf43f3d0f3f000f1000c0303c0c3f003f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf33c038f30e3c308f3c23ff08ff0e
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 174060677
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc7c031003c430fc000c330300c0f3f0fc
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00cf03efc0fbc0fdfcfc4303d003f4f002
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 302060677
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f100fc703f1f0fc7f0fc003c430fc000c0303ccc3f300f1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003fc00ff03e0000f0003f03f4f002cc0f400fdc03f4f03e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 558060677
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c00fd3c008f03e003c403f1000c0303c0c3f0303d
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 942060677
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc00fd3c008f03e003c403f1000c0303c0c3f0303d
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 1070060677
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03efc0ccf0020c0f400fd3c0fbf0fc003c430fc000c0303c3c3f003f1
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1294068677
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0080ce03c403030f0c3d
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 2574068677
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f080ce0ff4c3d03f7c020cc4c3c00c4cf000c0c303fc00f1
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 3854068677
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c2033800203f43fdf0080f100c43313fc003030c0cf030f0c3d
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 7694068677
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0080ce03c403030f0c3d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14094068677
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33803ff0080fd0ff43c203c4c3c0cc4cf000c0c303fc0c3d
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 15374068677
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fff0080ce0f380f130f4c3c00c3c3030c4cfd
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 16654068677
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f080cef0083fd30080c200f433103c4ff000c0cf030f0c3d
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 21774068677
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0080ce03c403030f0c3d
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 158068677
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0080ce03c403030f0c3d
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 222068677
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0c0c20ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 414068677
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0fc02fc0bcc203c4c3d00c0c3c3cf0f3d
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 478068677
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3c2ff080cef00bf023cf40fd0ff7cc2
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 542068677
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3c2ff080cef00bf0203f43fd000bcc2
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 606068677
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303fc0bcc20338c3d3cf4f3c00c0c3c03c7c02
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 734068677
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383330ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 862068677
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f130f433d30f0f3c00c0cf03fc0331
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfc2ff080ce330bcc2f00bf0203083c2
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1118068677
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccfc02fc0bcc203c4c3d00c0c3c3cf0f3d
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 1182068677
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc40f130f4c3c00c0cf03fc0f3c
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffc2033bcc2f00bf0203083c2
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 1246068677
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3033bcc2ff08333f008c3d3cf4f3c00c0c3c03c7f02
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 1326068677
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3f8c0f03fbc3df008cfef3c40f133c4c3c00c3030f0f0c3d
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 2606068677
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf31003c4303c300c403310f3c033f0000c330300c3c03ff0
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c33c203f0800fe03ff4f00203cf4c0fd00ff40cc2
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 14126068677
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0f00f100c3c3030f0c3d
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 15406068677
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0c40f100c3c3030f0c3d
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 16686068677
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff0080fe03c403030f0c3d
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 190068677
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0fc0203f43fd0f0833103c4ff000c0cf030f0c3d
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 254068677
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0080fe03c403030f0c3d
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 446068677
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0fcc2f00bf02ff080f130f4c3c00c03303cf0f3d
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 510068677
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c30ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 574068677
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3c2ff080fe0c0bf0203f43fdf00bcc2
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 638068677
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c303fbcc2ff08003f008c3d3cf4f3c00c0c3c03c7f02
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 830068677
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0203f83fe30f4cfd00c0c3c03c4ffd
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 1214068677
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f30ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 1278068677
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0080fe03c403030f0c3d
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1665276677
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf00f100f4c3c00c033000f033c
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf330bcc2030cf023cf4c02f00bf02
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1729276677
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c3c33008c3d0ff7c0203c4c3c0cc4ff000c0cf000f003d
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1793276677
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf403d00c40f130f4c3c0cf0f3000c0c3000f0f3c
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0cf3f0bfc2030ff023308302300bc023c0bcc2
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1857276677
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403d30f433d0cf0f3c00c003c30f00f1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c303030ccc2f008f02fc0bcc2
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 2433276677
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0f30fcfc020ff4c020f0803d0cc40f100f003033c0ff030f0c3d
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 2497276677
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033cc02f0080f303c403d00c003c30f0c3d
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 2817276677
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c303f7c020f0c0f100f4c3c00c0c3000c4c3d
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 2945276677
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cffc08f3df00bcc230f40f100f4c3c00c03303cf033d
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 3073276677
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40f100f4c3d30f0f3c00c0c303cc0031
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff080c30f0ff0203f7c020c0bcc2
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 3137276677
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0c0c0c3f30bc02fc080030cf403d30f4f3c00c0c3c03c4f3d
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 3457276677
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdf00bc3dc0f4c3d03f40f1c3c4c3c00c0c30c0c403d
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf303fc0fc33f3f33fcfcf3c3cccf30fcfff3
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 3713276677
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf0f083fdf0080f300f433103c4ff000c0cf030f0c3d
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 3844476677
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00800e03c403030f0c3d
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 3860476677
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00800e03c403030f0c3d
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 3879676677
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cff00803e03f80f130f4c3c00c3c3030c4cfd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 3892476677
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e033cc3df00803e33f00f100c00f030f03f1
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 3895676677
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00803e03c403030f0c3d
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 5249276677
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cff0080030f0c0f130f4c3c00c0c3000c40fd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 5505276677
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003cc3d00c0c3c03c7c02
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 5633276677
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00080f130f4f3d30f0f3c00c0c303cc0031
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c0c30f0c00fff080030c0bf02f308303
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 5889276677
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cff008033003c0f130f4c3c00c3c3030c4cfd
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 6209276677
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003cc3d00c0c3c03c7c02
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 6273276677
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fcc00f0f0bc02030803330f433103c4ff000c0cf030f03fd
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 7681276677
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc2033cf3df00bf023cf00f100c033030f0c3d
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 9345276677
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c0cc4ff000c033033c0c3c
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc20f0ff023cf43fdf00bcc2
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 9473276677
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc2ff083c3f0083023cf40fd0ff7f02
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10113276677
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0cf0ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 10369276677
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc20f0c30203f7c02fc08c3d00c40f130f003030c0f303cf0f3d
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 10497276677
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc20f0c30203f7c02fc08c3d00c40f130f003030c0f303cf0f3d
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 10625276677
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf003103c4f3000c0c300cc0c3c
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc20f0ff0203f7c020c0bcc2
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 10689276677
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc2ff083c3f0083023cf40fd0ff7f02
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 10753276677
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403103c4c3c00c0c303cc0f3c
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc20f0ff0203f7c020c0bcc2
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 10817276677
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c40f130f4c3c00c0c303cc0f3c
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c3030f0fcc2f008302fc0bfc2
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 11009276677
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f4f3d30f0f3c00c0c303cc0031
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff083f3033ff023ff7c020c0bcc2
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 11393276677
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2ff083f30c0bf0203f43fdf00bcc2
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 11457276677
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403103c4c3c00c0c303cc0f3c
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc20fcff0203f7c020c0bcc2
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 11649276677
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff00830303c403030f0c3d
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 11905276677
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303033fc02fc0bcc203c4c3d00c0c3c3cf0f3d
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 12033276677
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c40f130f4c3c00c0c303cc0f3c
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff083030f0ff02000bc020c0bcc2
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 12609276677
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033fc02fc0bcc203c4c3d00c0c3c3cf0f3d
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 12673276677
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc40f130f4c3c00c0cf03fc0f3c
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff083330fcfcc2f00bf0203083c2
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 14081276677
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0080ff03c403030f0c3d
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 15361276677
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0080ff03c403030f0c3d
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 16644476677
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff303bc3df00bc0ef3c40f133c4c3c00c3030f0f0c3d
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 16676476677
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0f00f100c3c3030f0c3d
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 16679676677
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfdf0c40f100c3c3030f0c3d
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 16682876677
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff008c3e03c403030f0c3d
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 16692476677
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0230f80f100c0c3c03f0c3d
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 16702076677
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff008c3e03c403030f0c3d
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 18049276677
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf008c3df0f40fdc0c40f100c0c3030f30f1
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffff0cc3f0f0f3c33f0fc3f
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 18113276677
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30c7c3100c3c3030f00f1
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00bc0330fccff
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 18305276677
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c0c3c03c7c02
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 18625276677
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4cfdf3f40f100c3c3030f0c3d
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 18689276677
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c3100c3c3030f00f1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 18753276677
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3df0080f100c0c3c30f7c33
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 19009276677
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cfdf3f4c3d00c0c3c03c7c3d
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 20494076677
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4303d0cff03ffc003c40ff03ffc003f0000c0f0f03cfc0303c
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffff3ffc00fff03ffc3ff3cf38ffce0fff4f0023c33bc03f
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 20500476677
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4f3c00c03f030f0cfc
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bfc2f00bf02f30bc0e
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 20503676677
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4f3c00c03f030f0cfc
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bfc2f00bf02f30bc0e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 20510076677
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3df0083f13ff00f130f4f3c03f03f000c00f030f0cfc
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ffff3803f30fcf0efc38c0ef30bfc2f03bcce
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 20516476677
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4ffcfff03f1f3f3c3c33f03f000c3c3030f03fc
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcfe3ffbc3ef3f7c0233fbffe
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 20519676677
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0fc7c3103c4c3d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcfe3ffbc3efff7c0233fbffe
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 20522876677
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc03c43f133f03fc00c03f030f0ffc
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33ffcfef00bc3e33f8ffe
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 20532476677
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe03ffc3e30f7c02f3f8ffc03c4c3c00c03f033f03f1
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 20535676677
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe03ffc3e3ff7c02f3f8c3d03c43f133f00300fc0c3c3ff0cfd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 20542076677
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4cfc00c03f030f03fc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 21780476677
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f7c02f0380f100c0c3c33f03f1
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 21783676677
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f7c02f0380f100c0c3c33f03f1
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 21799676677
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb78b739cd52de201b7354b788db9cd5000a0019694000556f2812de20002664b7880036cd0000000ca04002b6abbbc000b9aaeef0002800048c00000000602f198000180000a032eef0000196f281
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5be739ac7016e36e6b1c05bb739ac700019aade5c00000cb7970000daade5c05b806dac7016edcd62b805b80068ae016e36d62b8002e7355dd000a36d5774002b7355dd01520000c0805be7358ae
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788368956629) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x67396e7236e739ab7351b6a01b7355b6ab019600180018000), (unpackWindows 4 3 5 0x16e5bc40028000), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788368956629) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 21812476677
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f7c02f0f80f100c0c3c33f03f1
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 21815676677
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffff80fff0f8ffdf00bcfe30f40f10fc4cfc00c0c3c3ff0cfd
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 23169276677
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303ffc0203f43fd0f0833103c4ff000c0cf030f0c3d
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 23297276677
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c20ff7c020f0c33103c4ff000c0cf030f0c3d
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 23425276677
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf033103c4ff000c033033c0c3c
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc20f0fcc20ff7c02fc083c2
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 23489276677
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0ff7c020f0833103c4ff000c0cf030f0c3d
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
