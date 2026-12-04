import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c199M : Machine 4 := unpackMachine4 483417297
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0cd00080c2000430100c0c3000300c1
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 547417297
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc002030803e0c040c100c0c3000300cd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 611417297
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303340c200f830100c0c3000300c1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 739417297
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 803417297
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c200fb00203370cd03080c1cc04f01300403030c000c0c070c1
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 867417297
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030400c00c303030c0301
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc03ec0f80c203370cd300b0c2
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 931417297
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200f80330c040c100c0c3000300cd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1123417297
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1187417297
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1251417297
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000f80033003cc00c100334000c000c0303000c0400c2
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 99417397
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303340c200f830100c0c3000300c1
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 163417397
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0cd00080c2000430100c0c3000300c1
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 227417397
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc002030803e0c040c100c0c3000300cd
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 291417397
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303340c200f830100c0c3000300c1
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 419417397
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303340c200f830100c0c3000300c1
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 483417397
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e000c0cd00080c2000430100c0c3000300c1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 547417397
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc002030803e0c040c100c0c3000300cd
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 611417397
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303340c200f830100c0c3000300c1
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 739417397
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 803417397
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c04c0100c0c300030301
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03e00cc0c203370cdc00b0c2
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 867417397
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030400c00c303030c0301
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303300fb03e00cc0c203370cd300b0c2
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 931417397
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200f80330c040c100c0c3000300cd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1123417397
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1187417397
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c200f830100c0c3000300c1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1251417397
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0430c03303cc33c0ff000c0c303cc000c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30f0803e03343cd030833e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 99417497
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3073013c0403c00c303030c0301
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f80c233040cdc3370c2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 163417497
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f0c200f800203370cd03080c1cc04f01c00403030c003c0c070c1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 227417497
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c30803ec0080cdc3340c203073013c0403c00c0c300c070c1
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 291417497
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00f0c2c3340c200fb0c13c040c10c0403030c003ccc040cd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 419417497
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303340c200f830100c0c3000f00c1
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 483417497
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c0303340020308301030403c00c0c30000400d
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 547417497
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303340c200f830100c0c3000f00c1
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 803417497
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3000f0301
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fb002c3040cdc3340c2
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 867417497
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c100f030100c303030c3301
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c30803ec0fbc02f3040cdc3340c2
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 931417497
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0c200f8c330c040c100c0c3000f00cd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1123417497
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303340c200f830100c0c3000f00c1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1187417497
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3f8c3303f80c200f8cfe0307c3c0c0403c00c0c3030f00cd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 99417597
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303340c200f830100c0c3000f00c1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 163417597
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c303340020308301030403c00c0c30000400d
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 227417597
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303340c200f830100c0c3000f00c1
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 419417597
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff003c0cf00fc3cc0cf000c0c300cc0ff0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f833e030c0c203040cd0f343c2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 483417597
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc303340c200f830100c0c3000f00c1
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 611417597
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0433c03f03fc33c0ff000c0c303cc003c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30f0803e03343cd030833e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 803417597
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03cc00230340cd0308301030403c00c0c30000400d
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1187417597
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3c203340c200f83fc0c0403c00c0c3003f00c1
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1251417597
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3c203340c200f83fc0c0403c00c0c3003f00c1
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 35577217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80cd00080c20c040c100c0c30000400d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 35737217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3e03340c20c0403030c00c1
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1315897217
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c200f80c100c0c300c040cd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 2659897217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 2723897217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 2787897217
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 2851897217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 2979897217
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 3043897217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 3107897217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 3171897217
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 3299897217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030803e0c040c100c0c3000040cd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 3363897217
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c300004301
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 3427897217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c300007301
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c20008c02030803e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 3491897217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33003c033030803e30cc0c1033400100c0c300c04002
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3683897217
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030803e0c040c100c0c3000040cd
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 3747897217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030803e0c040c100c0c3000040cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 3811897217
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200340cd0f3430100c0c3000040c1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0f30f0803e00cc3f3
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 3939897217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 4003897217
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 4067897217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 4131897217
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 4259897217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 4323897217
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 4387897217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 4451897217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 4579897217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c300c04002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 4643897217
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 4707897217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c20008c02030803e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 4771897217
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc00f00f803330cc0cd000830100c0c3003040c2
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 4963897217
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c300c04002
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 5027897217
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c300c04002
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 5091897217
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30003c00f3000f8003300fcc00cd000080301000c030300030400c2
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 5219897217
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0c100c0c300c040cd
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 5283897217
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 5347897217
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 5539897217
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0c100c0c300c040cd
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 5859897217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0c100c0c300c040cd
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 5923897217
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 5987897217
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cf0c230080c200f80cd03070c1cc0403030c03013c070cd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 6243897217
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0c100c0c300c040cd
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 7715897217
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c200f80c100c0c300c040cd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 9059897217
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 9123897217
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 9187897217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 9379897217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 9699897217
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030803e0c040c100c0c3000040cd
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 9763897217
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0700100c0c300004c01
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30803e00cf00203370cd00080c2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 9827897217
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8033c0cc0c2c334002300b0c2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10083897217
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c002030803e0c040c100c0c3000040cd
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 10339897217
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 10403897217
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 10467897217
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 10659897217
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 10979897217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c300c04002
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 11043897217
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e00cc0c2c334002c00b0c2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 11107897217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033730100c0c300c04f01
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2c008c02030803e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 11363897217
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f803303040cd00c0c300c04002
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 11619897217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0c100c0c300c040cd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 11683897217
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c002030803e0c040c100c0c3000040cd
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 11747897217
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f800303040cd00c0c300c04002
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 11939897217
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e000c0c100c0c300c040cd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 12259897217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0c100c0c300c040cd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 12323897217
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2c337002030803e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 12387897217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cf0c230080c200f80cd03070c1cc0403030c03013c070cd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 12643897217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030803e00cc0c100c0c300c040cd
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 14115897217
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80c100c0c300c040cd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 15459897217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e000c0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 15523897217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c0c300004301
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e000c0c2c334002c00b0c2
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 15587897217
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e000c0c2c334002c00b0c2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 15651897217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e000c0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 15779897217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0100c303030c0301
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00fb03e000c0c203370cdc00b0c2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15843897217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c0700100c0c300004c01
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30803e000f00203370cd00080c2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 15907897217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c303007301
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e000c0c2c334002c00b0c2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 15971897217
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00cc0300fc03ec0080c2c308003
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 16099897217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 16163897217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 16227897217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c008c02030803e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 16291897217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c303007301
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc33f0cf0c2c337002030803e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 16483897217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 16547897217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 16611897217
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff340f0d0033433cd030040301000c030300c00400c1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33f303fcc003fc00ccc0f303c0800c2000f803f3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 16739897217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb003030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16803897217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c300007301
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003c00f0c20008c02030803e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 16867897217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003c00f0c20008c02030803e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16931897217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc003c00f0c230080c200f80cd03070c1cc0403030c03013c070cd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 17059897217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200fb00303040cd00c0c300c04c02
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 17123897217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e000f00330080c2c334002c00b0c2
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 17187897217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200fb00303040cd00c0c300c04c02
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 17251897217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c200fb00303040cd00c0c300c04c02
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 17379897217
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 17443897217
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c008c02030803e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17507897217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 17571897217
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33f0cc03e30080c2c30b033
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 17763897217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30730100c0c300c04f01
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03ec0cf0c2c334c02030803e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 17827897217
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03300fccc230080c2c30803e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 18019897217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303030c3301
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03e300f0c203370cd030803e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 18083897217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300f0c2c334002030803e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 18147897217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30730100c0c300c04f01
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300f0c2000b002030803e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 18723897217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c303004301
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f803330cc0c203370cdc00b0c2
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 18787897217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfc040c1c30730100c0c300c04f01
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff03330cf0c2300bc02030803e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 19043897217
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0c100c0c300c040cd
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 20515897237
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cc04f0103070f03030c3000c303003c0301
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00fc03ec0f80fec3340c2cf04fc103370c2
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 20515897337
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe00fc0c20f040cd00f8c0c0c040f000c0c3000300c1
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 20515897377
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f803f03340c200f830103040f000c0c3030303c1
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 20515897397
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f803f03340c200f830103040f000c0c3030303c1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 20515897537
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04cfc0ff0ffc0fc0c3c00c0c3003c00fc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3fe00fc0ff0f0803e0f040cd03080fe
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 20515897557
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f803f03340c200f830103040f000c0c3030f03c1
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 20515897577
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f803f03340c200f830103040f000c0c3030f03c1
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 20515897597
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f0ffc0c043f000c0c3003c0c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff803f03fc03e03340c20f080fe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 21795897217
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80c100c0c300c040cd
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 23075897217
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c200f80c100c0c300c040cd
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 24483897217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc03e00080c2000c0c1003400100c0c300c040cd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 24547897217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e030c0c100c0c300c040cd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 24739897217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3430103040cd3cc0cf000c0c300cc0ff0
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c30f0803e0cf83c3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 25123897217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d3c040c1c304c010c0400100c0c30c007301
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f300fc03e00cc0f3c0080c203370cd000b0c2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 25187897217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c0f800f30030830cd00c08003e00c34030100304f030000c030300300400cd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 36217217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf833e03080cd0f343c20c04cf03fc033000c0c303cc00c1
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 100697297
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c304c0c0c040f000c0c30c3c3301
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0fec00c303c30803e03370cd03080fe
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 100697497
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c13307cc10304f01fc070c10c070f030f0c3000c303003c3301
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f00c0fec3f830300f80c2c3080cd3f07fc1c33703e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 164697217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80c100c0c300c040cd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1572697217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300c040c2
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 2852697217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3003c003030803e0c0c0c1033400100c0c300c04002
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4132697217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f00f80030c0c0cd000830100c0c3003040c2
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 7972697217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300c040c2
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 14372697217
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c303040cd00c0c300c040c2
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 15652697217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0080c1c3040cd0c0730100c0c303004f01
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c300ff3033c0c0c3c00cc03c30803e000c303
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16932697217
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0c200f830303040cd00c0c300c04c02
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 22052697217
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c303040cd00c0c300c040c2
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 420697217
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030f083cd030803e0304ff00c04f3000c0c3033c00cd
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 804697217
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1cc04f0100c0c300c07f01
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc03ec3340c2c30b03e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 3428697217
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc200f833303040cd00c0c300c040c2
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 5988697217
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc08030d0033430cd030040301000c030303c0c000c1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f00ccc00f30303c303e0030830c2000f80c33
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 8548697217
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343010304cf000c0c303cc0ff0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c33e0cccfc20308cc20f0803e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 16228697217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd030bcc1c304cc10334f01fc0430100c0c30cc040c1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffccc33fccfc333cccc03e330bcc2c0f8f33
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 18788697217
noncomputable def c380tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x178800391dbde2000e4740006318201000001c9044002000391d0000000c8040004a98201000000006000438000180bc4e00006000005318201
noncomputable def c380tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7bca98c5d00014c631740004a98c5d002f2a6317417bca98c5d002e395317417b8e54c5d05ee01ca916f7b8072a4500003953176f7b8e54c5d
noncomputable def c380tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087477317) c380tlll c380tllr
noncomputable def c380tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5800373200163951cc8002000038e05e20000e3af78800038e002f8c6317417be318c5d05ef4c63176f7bd318c5d00018c63176f7be318c5d
noncomputable def c380tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x92a619880020e5466205e2395198af788e54662bde2000d928178807265200174c61cc8005e3187320010000d92af788072652
noncomputable def c380tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1554614066) c380tlrl c380tlrr
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3174141021) c380tll c380tlr
noncomputable def c380trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x630c593000001b168ef78e31866200012a3164c000530c593bde34c619880026318662bde32a61988002531866205e34c61988178e318662
noncomputable def c380trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdef2a622cc17b8e548b3bdee39522cc17bca988b3bdee000e2cc17b80728b300012a3aebc000530ebaf00018c3aebef7b80728b3
noncomputable def c380trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 453551) c380trll c380trlr
noncomputable def c380trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7b806cbc7002e3932f1c00bd3188bb002f8c622ec17b806cbc7002e000e2ec00b8e548bbbdef4c622cc17be3188b3bdef8c622cc00bca988bb
noncomputable def c380trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdef8c32f1ef7bd30cbc7002f8c32f1c17be30cbc7bdef2a32f1c00bd30cbc7bdee3932f1c00bca8cbc705ef2a32f1c17bd30cbc7
noncomputable def c380trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101886249927) c380trrl c380trrr
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101958387891) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101144168034) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x18c6298c4a981ca801c80018000), (unpackWindows 7 3 5 0x17bdc17b8017bde20bc40020000), c380t⟩
theorem c380tlll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlll.values = true := by
  decide +kernel
theorem c380tllr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tllr.values = true := by
  decide +kernel
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087477317) c380tlll c380tllr (by decide +kernel) c380tlll_closed c380tllr_closed
theorem c380tlrl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlrl.values = true := by
  decide +kernel
theorem c380tlrr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlrr.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1554614066) c380tlrl c380tlrr (by decide +kernel) c380tlrl_closed c380tlrr_closed
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3174141021) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trll.values = true := by
  decide +kernel
theorem c380trlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trlr.values = true := by
  decide +kernel
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 453551) c380trll c380trlr (by decide +kernel) c380trll_closed c380trlr_closed
theorem c380trrl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trrl.values = true := by
  decide +kernel
theorem c380trrr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trrr.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101886249927) c380trrl c380trrr (by decide +kernel) c380trrl_closed c380trrr_closed
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101958387891) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101144168034) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 22628697217
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343010304cf000c0c303cc0ff0
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc33e0cccfc20308cc20f0803e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 25188697217
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccd0f3430d000430103040cd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c382tll c382tlr
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fc0330cf8f3e0ccc03e0f08fc20308c020c08f023308c3e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 2212697217
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3040cd03070c133073013c04c3000c30300c07f01
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cf33fccccf3c0f8333030b0c200fb333
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 3492697217
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x203080cd03070c1c3373013c0700100c0c300c07f01
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f3ccff3333cfc330ccf03300f803330cf333
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 4772697217
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03fc3300f8c330ccc0cdc00830100c0c3003040c2
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 15012697217
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c636b5ad140000f16b358c636b5ad140d98003c258c62000f0967188003c2500016b5acd4000007451100016b5880400062d62016cd200006000000000180010e000060231480001800000000c8040020003a1d
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x80000e38006e2d6b4d001a01e2d35b388078b458c6201e2d167188078b45001b6b5ad35b388f16b458c623c5ad167188f16b456ce38b5ad140d9dad6b458c638b5ad16718e2d6b4503678b5ad140d98f16b45
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870687726405) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6ce36b5a36e318dad68db9c636b5a36c006e2d69bb001a000e6ec006dad69bb001a3c5a6ec00062ce6930366000123c0005ace6938c62000123c0025ad675a00098b59d680020f1675a9c62000123c000006e6ab
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b3880038e38c62000e38e71880038e36ce201e236e31880788db9c6201e236c0d980788db6ce23c5a36e3188f168db9c623c5a36db38e2d68db8c638b5a36e718e2d68db03678b5a36c0d98f168db
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58479962331) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342191442) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c0f16c5ad6b580018000), (unpackWindows 7 3 5 0x6cdb38ce318c6200340020000), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870687726405) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58479962331) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342191442) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 16292697217
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3ff0cc03e30cc333c0080c10337c0100c0c300c040c2
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17572697217
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f00f833333cc0cdf00830100c0c3003040c2
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1060697297
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd00f0400cd03c043f0c00c0400c10c03033f00ffc030f0000c03030033c0330c
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3303cc033303cccccf3033f8003e003f803c2003080cc203f08c033
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1124697217
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83330f083cd030803e0304ff00c04f3000c0c3033c00cd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 101017297
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb00303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 165017297
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f200f803203370cd03c80c1cc04f01000403030c0c0c0c070c1
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 229017297
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3c803e00c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 293017297
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300300f800303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 421017297
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303340f200f830100c0c3030300c1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 485017297
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f200fb03203370cd03c80c1cc04f01300403030c0c0c0c070c1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 741017297
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 805017297
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0f200fb03203370cd03c80c1cc04f01300403030c0c0c0c070c1
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 933017297
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c303033301
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cf0f203370cd03c803e
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1125017297
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03ec0f80f203370cdc3cb0c13c040c10c0403030c0c0ccc04cc1
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1189017297
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03303c8cf2f3c83010304c0c00c0c30f0300cd
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 101017497
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc04c3c00c303030c0301
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3c803ec0fb0cd3307cc103340f2
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 165017497
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c0700100c0c3030f0301
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f0f200f8032c3040cdc3340f2
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 229017497
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f0f200fb03203370cd03c80c13c07f010c0403030c0c3ccc070c1
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 293017497
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc0430100c0c3030f3301
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00f0f203370cd03c803e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 421017497
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303340f200f830100c0c3030f00c1
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 485017497
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef00c03230340cd03c83010304c3c00c0c30000400d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 741017497
noncomputable def c408tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6a01ea2c2a9a800048c03a601ea2c269a807a8b0011600006000e9800048c000000006026938000180aa4e000060269a800048c
noncomputable def c408tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9e99a4c403a601e931269a807a4c4aa6a01e931269aea3a8b09a6ba66a2c2a9ae99a8b003a7a8ea2c2a9aea3a8b0
noncomputable def c408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62790412464) c408tlll c408tllr
noncomputable def c408tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a6a01e9895d348003d1d4d52000f4740e9807a625aa6ba8e93100000003201aa6ba6693100e9ea3a4c49a6ba8e93100000078711
noncomputable def c408tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6a36739aa6ba8e98940020003c2d0001a659ce40e9ea3a62503a7a66989669ae99a625aa6ba66989669aea3a625
noncomputable def c408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927691802149) c408tlrl c408tlrr
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652924126404) c408tll c408tlr
noncomputable def c408trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x74d31d335553548f4cd5574d2cd33555354b34cd55001ccd46d340074751b4d001ccd32d34007474cb4d001c3d46d35d348f4cd55
noncomputable def c408trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7334c9da4d531d47554002000058e001c3d32769354b351d5574d23d475553548f51d5574d2cd47555d34c751d55
noncomputable def c408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328427617621) c408trll c408trlr
noncomputable def c408trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d523d32badd348003aeb4d52000ebadd348f4caeb001c000e789d348000383001c3d4676800733519da001d1d467693548000383
noncomputable def c408trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1354c751aeb74d2cd46bad354b351aeb74d31d46badd348f51aeb4d52cd32badd34c74caeb4d531d32bad3548f51aeb
noncomputable def c408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007011478251) c408trrl c408trrr
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953810906) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895091021) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 8 3 5 0xaa6b34d40e9800e4d52e9a40020000), c408t⟩
theorem c408tlll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlll.values = true := by
  decide +kernel
theorem c408tllr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tllr.values = true := by
  decide +kernel
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62790412464) c408tlll c408tllr (by decide +kernel) c408tlll_closed c408tllr_closed
theorem c408tlrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrl.values = true := by
  decide +kernel
theorem c408tlrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrr.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927691802149) c408tlrl c408tlrr (by decide +kernel) c408tlrl_closed c408tlrr_closed
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652924126404) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trll.values = true := by
  decide +kernel
theorem c408trlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trlr.values = true := by
  decide +kernel
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328427617621) c408trll c408trlr (by decide +kernel) c408trll_closed c408trlr_closed
theorem c408trrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrl.values = true := by
  decide +kernel
theorem c408trrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrr.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007011478251) c408trrl c408trrr (by decide +kernel) c408trrl_closed c408trrr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953810906) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895091021) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 805017497
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f200fb032c3040cdc3340f2
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 869017497
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10a8f1c5cc5dea3c7173010acf1c9b8042aec726e177abb1c9b85deb3c726e177a800058c042a3c726e00468000180000000006016938000180042a000163177a8f1c9b8
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177abb1c72d042b3c71cb577a8f1c72dbd5601e389410a8f1c72d042aec71cb4000007a811aad2000f07577acf1c5cc5deaec7173010acf1c5cc0000000c8061558078e25
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71600031180) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ab4800038200080001a3a155f278e5d8557c763976f55f1d8e5dbd57c9e3976abbe38ec5500218e4f15400072788410008000f4d400071d884100218e3b156abbe393c55
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2155f278bf3bd57c9e2fce155f1d8bf3855601e2fcef558078bf3bd57c762fcc0080003aea8556000120c0086393ae200218e3ab8aabbe38eae2aaef8e4eb8af558000483
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936549685986) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613514262317) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x278e3b1c1e39c9e38ec0078c7278e380018000), (unpackWindows 9 3 5 0x55775dea08540085eab855755a40020000), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71600031180) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936549685986) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613514262317) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 933017497
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303340f200f830100c0c3030f00c1
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1189017497
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3303c803e33f83010304c3c00c0c30f0f00cd
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 37177217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec0c80f2c3cb0cdc034c0d0334032
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 37337217
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 13 0x3b32210003ec886eec00f9d08b003e762ec00f9d000ccc88400000d0100003e8462dc000c000000030011c000c0bb700030001000f9d
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 12 0xbbb3eccb40200fb2d0083eccb422cfb32d8bb3eccb422fb332d8bbecccb6eef3332d08bccccb62ef3332d008ecccb6eefb332d
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 36909869) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 13 0x22fb32f28bbeccbcaeef332f208bcccbca2ef332f2008eccbca2ec001cebbb000738010001ce8bb03ecb6eec0fb2d08b000738023332f2
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 12 0x8bb003beaeec00efabbb03ebc802000efa08b003be80200faf208b03ebca2ecfb2f20083ecbc822cfb2f2bbb3ecbca2ec0faf2
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 12599374578) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 583072557) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 4 0x3e3ececcccc003000), (unpackWindows 6 3 4 0xbbb8bb08b008004000), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 36909869) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 12599374578) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 583072557) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1317497217
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03ec0f80f203370cdc3cb0c13c040c10c04030c0c0c30cc04cc1
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 2661497217
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c303030c0301
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00fb03e300c0f203370cd00cb0f2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 2725497217
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03e300c0f2c334032c3cb0c13c040c10c0403030c3001cc040cd
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 2789497217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c30c007301
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e300c0f2c334032c0cb0f2
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 2853497217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c30c007301
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003300c03e00c80f2c3c8003
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 3045497217
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c0c300004301
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0f200f8c0300cb032c0340cdc3340f2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 3109497217
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0c30c007301
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03e300f0f2c33403203c803e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 3173497217
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c0c300004301
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300c00fc03f0f2c33403203c803e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 3365497217
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0c30c004301
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3c803e30cf03203370cd00c80f2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 3429497217
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13c07f01030430100c0c30c007301
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f8c33f0cc0f2c334032f0cb0f2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
