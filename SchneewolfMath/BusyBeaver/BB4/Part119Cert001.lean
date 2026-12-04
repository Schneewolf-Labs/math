import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c83M : Machine 4 := unpackMachine4 10986297217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033730100c0c300c04f01
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cf0c2c008c02030803e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 12266297217
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cf0c230080c200f80cd03070c1cc0403030c03013c070cd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14826297217
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 16106297217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3c040c1c30430100c0c303007301
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cf0c2c008c02030803e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 17386297217
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 21226297217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c1fc040c10f04301cc040f000c0c30c3c0f01
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03f30f80fec3f80c2c308c0203370cdf00803e
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 22506297217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 23786297217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00fb033030b0cd300b0c2c304f01030430100c0c30cc040cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 746305237
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc10334c0c00c303030c00c1
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c0b03e
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 746305257
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c0c3030300c1
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c08033
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 746305277
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3340c100c0c3030330c1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03e0c0b3023c08033
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 746305297
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0803ec3370c10334c0c00c0c300304c02
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 746305337
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1c304cc1003300c00c303030c0c0c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303ccf023008302cc0803e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 746305357
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d03370cd03070c100c0c30303000d
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc0803e
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 746305377
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c0203370cd030403030c0c0cc304302
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 746305457
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040cdc337c0100c0c3030f00c1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c0803e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 746305477
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080cdc3340c100c0c3030f30c1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c0803e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 746305557
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc0803ec3370c10334c3c00c0c300304c02
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 746305577
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0cd300bc0203070c100c0c3030f00cd
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c3fb03303ccc3e3c0bf0200f80fe
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2026313217
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003043f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdff040cd0f073c13f070cd
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff8cfef3f83fef0f80fef00803e30fb0fe
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fccccf33fffb0330ccff33
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3306313217
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1ffc00c1c307cf000c0c3033c0ff0
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bfcd300b3cd03370cd0f34fcd
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe30fbc3e03fbcfe
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3ff330ccf3333ccc30f
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 4586313217
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cdf3c0ff000c0c3033c3ff0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c20008c02cf34fcdff37c02
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803333fbcfe30fbc3e03f83fe
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0ffc3c0cf003c30fccccf33fccf30f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 10986313217
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c333303ccc003e0c0080c02300cc33cd00304c0cd0cfc00030cc0c0f0f00ffc00fcd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 16106313217
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1ffc00c1c307cf000c0c3033c0ff0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02cf34fcdff370cd3f07fc103343cd
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfecffbc3e00fb03e30fb0fe
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33c0cc333cccff33
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 17386313217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00c1c307cf000c0c3033c0ff0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f008cc2f30bfcd0f373cd3f34c02
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ffbffec0cccfe00f8c3ef0fbcfe
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3ccff33c0ff33f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 21226313217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1160000c080458db5c7d0116d6d71f48b30003e2500018dbc804000736f201011601c79748bb80038f022fe36b6b208bfb5adac800011e6de40000000018059920000600000571b79022fe01b6b200000003201
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17f935ad6d75fe401b5b5d7f90dad6d7000838f36bc045807cb9b0008dae36bd7f900036c722fe01c65c8045b6b8fee011638f3fb88bf8db596200095c6d6f8002479b5be22fed6d65888b30000483
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1c791e6eb8db6b86b6a36d4038b5ad1b5a01b40018000), (unpackWindows 5 3 5 0x117f011645980020000), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 22506313217
noncomputable def c109tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3304f0c1fc30430c10ffc000c1cc307fcf00f3c0fcf03c3c00030cc0c030f0fc3c033f0
noncomputable def c109tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33340ccd33334c0cd3ff07ffc1f03343fc13cf07f3c10cf073cc13f307fcc1ccf073fc1
noncomputable def c109tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c109tlll c109tllr
noncomputable def c109tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c30830c2cc308f0020c00b3002fc00bf3cdccf34f3cd00f373ccd3f337fccd0cf340fcd
noncomputable def c109tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03e000f8c03e3ff083fc2cff0bffc23cf0833c2ccf08fcc20f30b3cc2ff30bf3c2
noncomputable def c109tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c109tlrl c109tlrr
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c109tll c109tlr
noncomputable def c109trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fbff3e303fb3f3e33cfbcf3e3fcfbf33ecccf8f33e30cf8f03efc0f8033ef0cf80f3e
noncomputable def c109trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffbcffecfffbf3feccff8f3fe33ff8c3fe3f3fbfcfef33f8f0fefc3f8ccfecf3fbc3fe
noncomputable def c109trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c109trll c109trlr
noncomputable def c109trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfc333fcccfcc33ff00fc033ff0cfc0f333cccff3330ccccc033f00cc0333cccccc03f
noncomputable def c109trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccffff33ffc0ff333fcc3ffffcff3f3f3fcffcf3f03cfccf3f0fcfcc0ff
noncomputable def c109trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258879) c109trrl c109trrr
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c109t⟩
theorem c109tlll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlll.values = true := by
  decide +kernel
theorem c109tllr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tllr.values = true := by
  decide +kernel
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c109tlll c109tllr (by decide +kernel) c109tlll_closed c109tllr_closed
theorem c109tlrl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlrl.values = true := by
  decide +kernel
theorem c109tlrr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlrr.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c109tlrl c109tlrr (by decide +kernel) c109tlrl_closed c109tlrr_closed
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trll.values = true := by
  decide +kernel
theorem c109trlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trlr.values = true := by
  decide +kernel
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c109trll c109trlr (by decide +kernel) c109trll_closed c109trlr_closed
theorem c109trrl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trrl.values = true := by
  decide +kernel
theorem c109trrr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trrr.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258879) c109trrl c109trrr (by decide +kernel) c109trrl_closed c109trrr_closed
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 23786313217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f3f03308003e300ccc0cd0cf34f0f0000c33030003043002
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 746329537
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf07ffc0ff33fc3ff00c1
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c02f00803ecff4ffd03f70fd0ff7ffd
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 746369237
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccffc000c03333f000c0c300fc0ff0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f040c1cf30fccff330c1
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e300bc0200f8ffdc3f43fdcff7ffd
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 746369257
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc03cccf333f000c0c300fc0ff0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc103f73c103070c10f04fc1
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 746369277
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc03cccf333f000c0c300fc0ff0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc103f73c103070c10f04fc1
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 746369437
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3ff0f0f0cfc0fc33f000c0c30f0c0ff0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc103070c1cff0ffcfff03c1
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c02f00803ecff4ffd33f7cfd0ff7ffd
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 746369457
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c0c300fc0ff0
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff040fdc3f73c103070c10f04fc1
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef00803e30fbffd0ff73fd3ff4c02
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 746369477
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c0c300fc0ff0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc103f73c103070c10f04fc1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 746369537
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c0c300fc0ff0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc103f73c103070c10f04fc1
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 746369557
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc03fccff33f000c0c300fc0ff0
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7fc103f73c103070c10f04fc1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8c02cff4ffdfff7c02
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff83fec3f8cfef3fb3fe
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 746369577
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e5bb9deb13396ee77ac45c57b9deb11b15ee77ac4265bb9deb11715807b9986c5601ee6600006e77790000000006016648000180011601ee660045ee77ac4
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae200016380024ef5cae01160000c097158000302000800016388b88f73bad8ae23dceeb62b30003da500013bbc8048b30003da500083dceeb72d88f73bad
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb6201ed73804cee776d6ce733bd72d80026e775be22e201ed739b1ccef5cb626733bd72d804ccef5cb68ae33bd72bb2d8cef5cae5c733bd72da39ccef5cb6
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22cc000120e2b30000483ce5a3dce37971580038ee6c56000e3b80458f738de265a3dce37a39cee776d66c73b9ddb5899cee776d6ce73b9ddb5a3968f738de
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1588314207958) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599364951214) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7bdcee3dcc0018000), (unpackWindows 19 3 5 0x19ce639c93396c72b8e404ce5b18ae245c7396c72d265ad8ad715808b8acc45980020000), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1588314207958) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599364951214) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 746377217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f070c100c0c3003043c1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3f803ec3f4c02f008c3e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 3306385217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080fdc3f400203070c100c0c30000403d
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f0803ec3083c2cf08033
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 4586385217
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00fb3c23f0b03330080fdc3f40c100c0c30c3043c2
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 5866385217
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c0333f0803ec0cc3c2c3f4c02c30403030c00c103f73c2
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 8426385217
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x800016380020e13bad01160000c080023193bad0001384c8048b30003ca50009064eeb40458e0c9e80116c6327a0045c18c9e8000109c26e000000001805992000060000032709b8011601c27400000003201
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22e8000e19c007419385f001c384e17c8bd007064f22f5063193c8bd0e0c64f001cc64e17c8b300004830008c9c173800242705ce0117064f5080004277712011601e6868045b193d420116384f5088bd318c64f
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52918034) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x384e0c9b19384e0c9c00380e0c8318c6300018000), (unpackWindows 4 3 5 0x11645980020000), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52918034) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 9706385217
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f400203070c103f4301cc0400100c0c30c004f01
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c033c0cc00fcf08fc2030b0c20f0803e
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 12266385217
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f0bffd0ff73fd3ff4c02
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0ffb3fe3ff8cfeff0803ef0fbcfe
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3ff330ccf3333ccc0cf
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 16106385217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0fd300bc02c304c3d00c0c3003040fd
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3fb03303fcc3e3f0bfc200f80fe
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 17386385217
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0fd300b0c100c0c3003040fd
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc03ecf08fc2ff08c3e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 18666385217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2f00bcfd30083c2c3f70c103f7c3000c0c300304cfd
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc33fffb03330fc3fecff8cfe00fbc3ef3f8ffe
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21226385217
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1cfc0ff000c0c300fc3ff0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023ff7ffd30083fdff040fdc3f73fd
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3f803ecf08fc2ff08c3e
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fffffe0ffb3fe3ffb033
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 22506385217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd3008fc1ff040fdc3043c100c0c3003073c1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0fec3fb033ff0803e0f0b3c23f08c3e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 23786385217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fb3c23f0b03330080fdc3f40c100c0c30c3043c2
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 746393237
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033300803e0fcc0fd03070c1333003030c300cf3330fd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 746393257
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3300803e00cfcf3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 746393277
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03300fb03e0fcf0fdc3040fdf33003030c0ccc0304c02
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 746393337
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30033300cccfc330f0cf3c33ff0cccc03c30cf0c33030000c03030030c33f30
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cc0f33030cc0fc333f0ccc330330cccc30030c330333c0c30c30cf0c
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf008330233ff4ccfd30ff43002003f4ffcc00304f3cc3f33333cccff30c0fd
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff30ffccc3f3333cc03f30cfccc33333cccc033000f80c3e330ccc0f3
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 746393477
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7cfc00c0c3033f00c1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f00803ef0f83f3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 746393537
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc0cff0f3fcfcff0f0fc000c3303003fc3f0fc
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00bc0fd0c0080fc13fff3fffc00304c0fd
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe00ff833fe3cff8f0fe3c0fbf03e0c3fbf0fe
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccc0330fff8fffeffffbc033
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 746393577
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0200f80fdc3f4c02f3f00c100c0c3033f30c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f3cff8ffe33fbcfe0ffbffe
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1066249237
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0200f80cc00c0cf000300c1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1066249257
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0200f80c100c0cf0033000d
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1066249277
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0200f80c100c0cf003303cd
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1066249377
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333ff003303f000c0cf0f3c0ff0
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bfcd30083cdcf300c10f04fcd
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c144tll c144tlr
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf0333ffbffe03cfcfe03f8cfe30f8f02fc0803ef0f83fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1066249437
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f0c3c03f0cf000c0c30f0c003c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0200f83cd03370cd33373cd
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1066249457
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0fb03330083cdcf3403e33040c1c304cf000c303003f0c0d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1066249477
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc03e30f8c023f37fcdf0083cd03070c103f003033c3cf0c3f33cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1066249537
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c10f373fcc3f03fc0304ff0ffc3cf000c0cf00fc00fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cc3fe33fbcfe3ff8c3ef0fbc02ff34c0200f80fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1066249557
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c103f30fc00c0cf0f3c00c1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3e03fb0fe300bc02cf34fcdff3403e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1066257217
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x340cd3f043c1cf07fc10307cf000070f000c00f033c30c1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc0fe00f8c3ec3f80023008fcd0f373cdff37c02
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1066265217
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f803e300bc0230f8fcd0f373cd030403033c3cf0c307fcd
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 4906289217
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d173b6e9057060133b6500013b3c8040020133b2d01173b6e9048b82676db0a2e099db6c00458009998000000006000002676790833200266600000003201
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e0002593e8b8000964fa2e899d97b88b30000483664c000120c045813385a5d1604ce1697060000ca683320000c08002000058e000899d96f88ba26765ee
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656264962) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4cec04cc0048000), (unpackWindows 10 3 5 0x20ccd17422e945c08b82e0c5d16022c0020000), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656264962) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8746289217
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080c103343cd3cc0cf000c0c300cc0ff0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333f0803e0cfb0f3
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 11306289217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23fc00c100c033033c03cd
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f30cfb033cccf3f3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 21546289217
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23fc00c100c033033c03cd
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f30cfb033cccf3f3
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 24106289217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23fc00c100c033033c03cd
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f30cfb033cccf3f3
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 25386297217
noncomputable def c157tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xa79d7bd5e29e4fef5f0026bbbd5e29e6eef578026d7bd5e0001bdd530a793fbd5e1944024f180000000c0042c024f18c510093c600320ef578
noncomputable def c157tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb2e9a64003bd6699000b2e99669e4f72e650048328a54003bd5631e5924f7114003288c11000dd51004000f48c1100424f48b6bc493dc45
noncomputable def c157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50177) c157tlll c157tllr
noncomputable def c157tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5a9b2eb3966a6cbace55a972eb3966a5cbace5e6972eb3969e75b2ea5125720cab405b5b2ea5026bacba969e6eb2ea5026d6cba965acf720c5
noncomputable def c157tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x29e402593e00c24f7928010000b0ee59000449abc400112610b00018099440006025a9ef5b3966a7bd6ce5e69ef5b397144000602
noncomputable def c157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 247611501797) c157tlrl c157tlrr
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1525362341) c157tll c157tlr
noncomputable def c157trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xa793fba75805a0ee9d6a79d6c7ae8058fee9d60263fba75809aeb1ebaa79bac7ae80320c9e8a96b009c5ba9e4f73c82a793dc7ae809b5b1eba
noncomputable def c157trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x26a493f9eee6924fe7ba9e75ee9d612525baf796a493f9eea79bbba75805b5ee9d6a7983ba75805aeee9d6026bbba75809b5ee9d6
noncomputable def c157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 2584668630) c157trll c157trlr
noncomputable def c157trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xe69ef5e7b8b18000903e69b2ee7b96a7bd79ee9a9ef5e7bb9a5cbb9ee5a9b2ee7b96a5cbb9ee9a9720e7bb9a5c839ee9a972ee7ba6a6cbb9ee
noncomputable def c157trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x397bbd7bb331e720ef2e67acbbbb3e5eb2eeece67bbd7bb300c25bddee679cbbbb331e0096cff97893fb73e7c24fedcf979cbbbb3
noncomputable def c157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 73417099523) c157trrl c157trrr
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 97270643182) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 297657686) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 2 6 0xd7bbbb83b3fb6f7ef5832b2e72ed6cbac7203dc25b24f009000), (unpackWindows 16 2 6 0xa79af196be699a95a9026125e59016c5165100c10b004000), c157t⟩
theorem c157tlll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlll.values = true := by
  decide +kernel
theorem c157tllr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tllr.values = true := by
  decide +kernel
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50177) c157tlll c157tllr (by decide +kernel) c157tlll_closed c157tllr_closed
theorem c157tlrl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlrl.values = true := by
  decide +kernel
theorem c157tlrr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlrr.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 247611501797) c157tlrl c157tlrr (by decide +kernel) c157tlrl_closed c157tlrr_closed
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1525362341) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trll.values = true := by
  decide +kernel
theorem c157trlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trlr.values = true := by
  decide +kernel
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 2584668630) c157trll c157trlr (by decide +kernel) c157trll_closed c157trlr_closed
theorem c157trrl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trrl.values = true := by
  decide +kernel
theorem c157trrr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trrr.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 73417099523) c157trrl c157trrr (by decide +kernel) c157trrl_closed c157trrr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 97270643182) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 297657686) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 3626313217
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32010001678c8060be8009ac822fa0d7eb220be835fac822fa0026a620be8009a980000000060000056cf18001160026a608be8009ac8
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45800030282fa0000c0b1058135b750117afd6dd7105ebf5b750131afd616710c6bf5859000804d6cb404c0135859c43004d61640458135b75
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4064649678117) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3105801aefe22cc000120e188035f5d622fa04d656a0be800096a2620002575a18800095d600095b3d63b1058000ea601169adbaf8988035f5d6
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5f64002595c9887eb6c2f8621fadb0bd7d9001afb326209adb0be18826b6c2f5f64000120c00026b679300089adb0bc0027eb6c2f
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1637187847299) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6be006935b6bf5026b5b3c0048000), (unpackWindows 11 3 5 0x105f48bee2180130beca1881310c416022c0020000), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4064649678117) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1637187847299) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
