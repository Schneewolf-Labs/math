import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c95M : Machine 4 := unpackMachine4 1063089337
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1725e1fa7c80117a7e9f2004583987c05c960e61f00045e1fa7c822c80026e608b8001cc2c0000000060000061fa7900001a7e9e424b8001cc2c
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8fd3f4b4002730fd2d22e5cc3f4b64b9730fd2d0000fd3c804045813781192d80026f4004580002010000000c8057058000e25
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590725421000) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b903985be92e40e616f9725bf4f96922c80000c08002000058e0117cc3e5a5725f30f96992e4fd3f4b572581378315c960071984045bf4f969
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b28000120e4b800095de92d800029c9643000048322e5a7e96fa4b969fa5be22e587e96fa4b961fa5be0009a7e96f88b800095de
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 639608254) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599482760493) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x39a7eb0fd03987e9fcc3c0048000), (unpackWindows 10 3 5 0x24b9117292e045c24b62e4b011645900020000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590725421000) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 639608254) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599482760493) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1063089357
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c1003300c00c00f0c3c0001
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3f8002cf04fc13037002
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1063089377
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c10c00400c10330430f0000c00f30303c0c00c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300ccc0fec00cc003e00f34c0020c0080f3e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1063089397
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1278c8040458131611000949524b004580002010000000c804002524f92c22d800524b0000524f180000000006000003e4f18022c800262600023e5492c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12a49e4c04582927b322d800257196430000483000127c9e4c002000058e0008f93d638045ca92a3d011727ca8f40458292a3d22c80000c08002524f58e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564844493349) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x292a3e5400292a4814949f2a49ef93c0048000), (unpackWindows 5 3 5 0x116c011645900020000), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564844493349) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1063089437
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1cc3040cc1003043001cc00430c1300f33330303c00330000c330300ccc0cc3c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033303f8ccfe00cf8003e300f8c33e33334c0cd03337300d0cf0733c1ccc34c002
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1063089457
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c01030403c00c00f0c3c303c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc1303403e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1063089477
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1725b1fa7c80117a7e9f21725a6ec7c801169bb1f00045a6ec7c80116c7e9f208b8001ccac22e400732b000069fa7900000000060000031fa79022c80026e624b9001ccac
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92e5763f4b40023f4fd2d5c9600038940025d8fd2d22e5763f4b40003f4f201011604de04404580002015c320026f4172c8009bd00000000c8057058000e25
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590725421000) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b926ec5be92e49bb16f88b200003020116fd3e5a5725bf4f9690008000163a4b901376650117763e5a48b8013766592e4fd3f4b5725813793122e404dd995725dd8f969
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8668000120e59a00004835c3200029c972c8000a72590c000120e4b969fa5be22e0002577800269fa5be22e4c7e96fa4b931fa5be22e5a7e96fa4b900095de
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 589276606) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599482760493) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xd3f4c7e809bbf4fbb1e9bb00048000), (unpackWindows 10 3 5 0x172cae1992e445c88b82e4b011645900020000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590725421000) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 589276606) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599482760493) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1063089537
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00cc0f3e303f8c002cc03403cd000f80cc10c00400c10c3c0003003cc0c0f0300f033c1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1063089557
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c00f0c3c303c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c0f80fec3fb002cf04fc1303403e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1063089597
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1378c8040458131611000949d26b004580002010000000c804002526f9ac22d800526b0000526f180000000006000003e6f18022c800262600023e749ac
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13a4de4c04582937b322d800257196430000483000137cde4c002000058e0008f9bd638045ce93a3d011737ce8f40458293a3d22c80000c08002526f58e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564844493349) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x293a3e7400293a4c149cdf3a4def9bc0048000), (unpackWindows 5 3 5 0x116c011645900020000), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564844493349) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1063097217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c00f0c3c0c01
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3f8002003700d3037002
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 1063105217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0fec3f803e3037002c0fb3c1c3043c1300403003c30f00304fc1
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 2343113217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003c0fe303700200fb0fe
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 3623113217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0400100c00f0c3c0c01
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8033003c03e3034002c0080fe
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 4903113217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c00f0c3c00c1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003c0fe000b00200fb0fe
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 6183113217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003c0fe303700200fb0fe
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 8743113217
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8b000002010008bd379a6b80117ee69b5bc80116400009b98000000000018000000d3711180000006e39a6900008b0039a6b8
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x22dcb0734de55000046f34dc2d0008be69b8e4522dcb00000e25000006e22320100000c734d2010008b00137711000040734dc2d
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c111tll c111tlr
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x22fd26f34dae300004d371cd2f22fd20734dae30116e0001cd2f22c860000048300000e69b88930116ee69bcd2f0116ee69b55de000046e39a5b60116e000095de000040000058e0008bd371cf690008bd36b7779011640000030200004d371158e0117ee69b8972
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 613301720768085) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xd371ce69bc0001c6e39ad379a0039ae69b8e69b5d37116f34d0734d0000900000), (unpackWindows 6 4 5 0x117e0116e0008b011640000400000), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 3) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 3) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 3) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 3) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 3) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 613301720768085) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 10023113217
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1000700100c00f0c3c0c01
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc3f8033003c03e3034002c0080fe
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 11303113217
noncomputable def c113tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0333c03cf030fc030f0000c000f0303c00cf0
noncomputable def c113tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d0cf043fc10c03400c10f00433010fc0403c1
noncomputable def c113tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c113tlll c113tllr
noncomputable def c113tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cdcc3373ccd00f343f0dcf034330dccc373f0d
noncomputable def c113tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc230c08cf0230308cc0200008c0020c0083c02
noncomputable def c113tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c113tlrl c113tlrr
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c113tll c113tlr
noncomputable def c113trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe033f8ccfe30ff800fe33f08003e030f8c0fe
noncomputable def c113trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c0cccc33303ccf0c33c00ccc033030cccc33
noncomputable def c113trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c113trll c113trlr
noncomputable def c113trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0fc003cc00f0303f0ff3c03cf0cf3c0fcc000f
noncomputable def c113trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3f0ccfc0f3ccf0fc0c3cc30fc3c3f00cf
noncomputable def c113trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c113trrl c113trrr
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c113t⟩
theorem c113tlll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlll.values = true := by
  decide +kernel
theorem c113tllr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tllr.values = true := by
  decide +kernel
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c113tlll c113tllr (by decide +kernel) c113tlll_closed c113tllr_closed
theorem c113tlrl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlrl.values = true := by
  decide +kernel
theorem c113tlrr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlrr.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c113tlrl c113tlrr (by decide +kernel) c113tlrl_closed c113tlrr_closed
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trll.values = true := by
  decide +kernel
theorem c113trlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trlr.values = true := by
  decide +kernel
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c113trll c113trlr (by decide +kernel) c113trll_closed c113trlr_closed
theorem c113trrl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trrl.values = true := by
  decide +kernel
theorem c113trrr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trrr.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c113trrl c113trrr (by decide +kernel) c113trrl_closed c113trrr_closed
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 16423113217
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03300fc0fe303700200fb0fe
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 21543113217
noncomputable def c115tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0ccf00f3c030f0000c000f0303c00cf0
noncomputable def c115tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0403c10cf043f010c0043c010cc0400c1
noncomputable def c115tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c115tlll c115tllr
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c08cc0230c0b3fcd00f3733cd3000b30cd0fc373f0d0cc37300d0f0373c0dccc373ccd
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c115tll c115tlr
noncomputable def c115trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f800fe303f8003e33308c3c233f080c3e
noncomputable def c115trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc0f33c3ccf0c3330ff8cffec00cf0333
noncomputable def c115trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c115trll c115trlr
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff0cffc0ffccf3f30cff0f3fc03fccc3f030ff0c3fc00ff03f3c3fcc003f300ff033f
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c115t⟩
theorem c115tlll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlll.values = true := by
  decide +kernel
theorem c115tllr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tllr.values = true := by
  decide +kernel
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c115tlll c115tllr (by decide +kernel) c115tlll_closed c115tllr_closed
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trll.values = true := by
  decide +kernel
theorem c115trlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trlr.values = true := by
  decide +kernel
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c115trll c115trlr (by decide +kernel) c115trll_closed c115trlr_closed
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 22823113217
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f04c0100c00f0c3c00c1
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f803300ff03e303700200f80fe
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 24103113217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30343c1cf04fc130040c100c00f0c3c30c1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc3f803300fc03e030b0c233080fe
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1063129237
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133070f0f033c3000c303003c0c01
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00cc03ec0f80fe33f7cfd3f07fc130f7002
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1063129257
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c1c3c3c0c00c3c3003c3001
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03e03fb0fef3f4002ff04c3d33f7002
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1063129277
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c3c0c00c3c3003c0c01
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3fbcfdff04c3d33f7002
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1063129337
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c307c0cc030c0c30040f0c3c0c3000c3030f0c000c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe00cf03ec00803e03f80fdc3f4fc10f073c130f4cfd
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1063129357
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3070f000c3c3003c3c0c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f04c3d33f403e
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1063129377
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07c0103070c1c3c3c0c00c3c3003c0c01
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe00ccc3ef0f80fef3f7002ff04c3d33f403e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1063129437
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c3c3c00c3c3003c0c01
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f80fec3fbcfdff04c3d33f7002
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1063129457
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c1c3c3c3c00c3c3003c0c01
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03e03fb0fe33f7cfd3f07fc130f7002
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1063129477
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c13007c01c304cfcf3c3c3cc3c0030f0c00f033c3cfc
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f8033f0fbc0200f80fefff73fd3ff7cfd30f4cfd0ff7002
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1063129537
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307ffc30073fcf3f03fc3ff3c3ccfc0ff0c3c0030f0c00f00fc0cfc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ffb3fe03fb00200fb0fecff4cfd0ff4fc10f073c130f4ffd
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1063129557
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3070f000c3c3003c3c3c
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f04c3d33f403e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1063129577
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c3c3c00c3c3003c0c01
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00cc0fec3f8cfef3f700230f7c3d33f403e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1063137217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304c0100c00f0c3c3c01
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f07fc130f403e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1063145217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f73c1c3043c13f07cf030070f000c00f033c00c1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccfe03fb0fef3fb002f008ffd0ff73fdfff403e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1063153237
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c30700c00c00f0c3c0ccc
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe00cc03e3f04c3dc0080fe
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1063153257
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04c0103070c103330cc00c00f0c3c0ccc
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf0fe00ccc33c00803e00f703d30f40fe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1063153277
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04ccc00c00f0c3c0c01
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe00cf03e30f700200f80fe
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1063153377
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c13330c0100c00f0c3c00c1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fec3f8033c0f833e30f700200fb33e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1063153457
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c133f3cfc00c00f0c3c0c01
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303fb0fe00cf002ff04c3df0f403e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1063153477
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c133f3cfc00c00f0c3c0c01
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fec3f8033c00803e3f07fc130f7c3e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1063169237
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c330c01030400c00c00f0c3c00cc
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc130f403e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1063169257
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb0023f0403d30f403e
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1063169277
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103040cc00c00f0c3c30cc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc130f403e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1063169337
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccccffc0c0cc03fc033f0ccfc03ff0303c03f30cfcc33330000c0333003cc003f0
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf040fc1cf3040cc10f30433c10c307300100304cfcc30f300fcc0c00730c1
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd03ff4cffd0cff43cfdcf3f733fd033f430fdcc3f7333dcff07303dcfcf4ccfd
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ffb003330ff8ccfe00ff80ffe33cf8c33e03cf8c03e30008003e00cf8c0fe
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1063169377
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330ff003303f000c00f0c3c33f0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f73c13f070c1cf30c0103043c1
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3023c0b0020ff73fd3ff4302
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcc033c3f83fecff80f3
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1063169397
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf04303d0c00400c100f04c0cc033300cf0000c0c0f000330cccc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330cccc0cfe333fb0033000f800fe0ccf7333d30008c0fe
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1063169437
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc0ff0cfcf3f33fc03f0c3cf0f00f000c3c30c3c30fc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f803300fbcfdc0080fe30f4fc1ff043c103070c1cf04cfd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1063169457
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103040fc00c00f0c3c30fc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc130f403e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1063169477
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c103f30fc00c00f0c3c0c01
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f80fec3fb0023f07fc130f403e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1063169537
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3043c130043fccff00c103f33f03fc30f000c00f00fc30fc
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe00cf0fe00f80fe0ffb3fd3ff4cfd3f04c3d0ff7002
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1063169557
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103040fc00c00f0c3c30fc
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb002cf04fc130f403e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1063169597
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130043fccff00c103f33f03fc30f000c00f00fc30fc
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff803300f8ffdc0083fd30f4cfdcff40fe
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1063177217
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fb00230f40fdc3f403e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1063185217
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303fb0fec008fc130f403e0f040c1c3070f000c00f030073c1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 3623193217
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd003f7003dcc0f430fd0cf0430010030433f0000c0c0f003fc00fc1
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c0ff3303cc03f33033c03fe03ff8003e0fff4c002303fb0033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 4903193217
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c033033c0fe30f700200fb0fe
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 6183193217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c00f0c3c00c1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f0fec00803e03f8033
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 8743193217
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x8bee9b9ec5000040774dcad0008b9e9b9ec522dcb00000ea500000cf74d2010008b00137711000046cf4dcad00000000032010008bd367a6f80008b000002010116400009b98000000000018000000d3731180000006e7ba6900008b003ba6b8000006e623201
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x117eee9b3d5700004d373dd2f0117e9e9b3d5700000ee9b989322c8600000483000009e9b98930116e0001dd2f0117e9e9b9af6000046e7ba5b60116e000095de000040000058e22fd50774d9e50008bd373df69011640000030200004d373158e0117eee9b9af6
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 615543655946725) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0xd373d0001d6e7ba003bad367aee9b99e9b9ee9b39e9b3d37310774d6cf4d0000900000), (unpackWindows 6 4 5 0x117e0116e0008b011640000400000), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 3) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 3) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 615543655946725) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10023193217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1cc04f01c30700130070f000c00f00004301
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc3f8033003f0c200fb00230f400203080fe
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 11303193217
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd0fff430fd03f07303d0cff430010030433f0000c0c0f003fc033c1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c0ff3303cc03f33033c03fe03ff8003e0cc080f02303fb0033
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 16423193217
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fc0fe30f700200fb0fe
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 17703193217
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c13007c0100c00f0c3c00c1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3f803303fcc3e30f700200f80fe
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 21543193217
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd0cff433c103f07303d03fc03001000c0c0f00cfc000c1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03fff003303fccc0ff303f803fe0fff4c002000f80ffe
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 22823193217
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04c0100c00f0c3c00c1
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fc0fe30f700200fb0fe
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 24103193217
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43c1cf04fc130040c100c00f0c3c30c1
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3f803303fc03e0f0b3c23f080fe
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 8871041217
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c03e030b0c2c0fb0c13304c0100c30300307002
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 15271089217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc1c330430c10030700c1cc304c3300c0040330000c03030c0cc33001
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00ff033e300f8033e30cf8c0023030800cd0f3073cc1c0334003e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 15271097217
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc03e00cc0c2c337002c30b0c13c040c10c0403030c0c01cc040cd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 15271113217
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff00c00733f0cf3c033f00ffc030f0cc3c03330000c030300fcc03cf0
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcd00f3703cd30f3700cd033343f0dc0304330d003370ccd
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033330ccf0033033fb0cfe00cccccc20f3080cc230008c0c2c3308003e
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cfccf3fc0cfcc33f03cfc0c3fc30fc3f33c3ccccf33c00fc033f
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15271177217
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f040c100c0c3030070c1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fb0fe00cf0c2c3f7002030803e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 21671049217
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c0c0100c303003c00c1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fec3f8033c30803e3037002030b03e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 21671113217
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c133c03f000c00f0c3c33f0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302030b3cd3f370023c34ccdcf04fc130343cd
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe00fb03e33083c2cf0833e
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff03f0cff33f03cc3f30ccf3333ccc03f
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 21671153217
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc130040c100c00f0c3c30c1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300fccfef3f803300f80fec0080c2c30b0fe
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 21671193217
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13fc0c0103043f000c00f0c3c33f0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3fd3ff4cfdcf04fc130f43fd
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ff8fc2c3083c2cf0803e
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f0fcf3f33fcc0ff
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 2535041237
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080c1c3043cc00c000c0330c01
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f300cc0f3c3cf3f3
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 2535041297
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03070c1c0083cc00c000c0330c01
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3f3f303cf0f30fccff3
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 2535041357
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0080c10c07301c304001c0040cc00c000c0f30c01
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3fcc00f033f0f30fcc0330f0803e03cf3f3
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2535041497
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00803ec304c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf3fcc3f3cfcc0f300ccc33c3ccc0f
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2535041577
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20f0b0c1c0080c20ff0c0100c003c03f00c1
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cff3003c0cfc3cc3f300f803303cf3f3
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 8935057217
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1c004f30000433000c3030ccc0c01
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cd3c340cd3334c0d0c3400dcf04fc1c03730d
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0fe0cf803ec0fb33e0f080c2c308302000b002cc0b3c2
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c30f3fcc00f033f0f30fcc333cff803303cf3f3
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8935065217
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f01030733000c30300cc0f30
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33023334fcdc0080cd3f04c0d3c370cd
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c3fb3fe00cc33ecf0803ec0fb33e
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3c0cf0f3cff3c3cc3f3cfcc00f
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 8935073217
noncomputable def c179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200fb002cc0b0c2c334ccd3034f0d0334fcd
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c179tll c179tlr
noncomputable def c179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc333cccc0f3cff80330cfb33ec3fb033
noncomputable def c179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcfccff3003f30f
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tll.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tlr.values = true := by
  decide +kernel
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trl.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179trr.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 8935097217
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c13004301cc04f30000433000c3030ccc3001
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3c340cdc334c0d0c3400d3304fc1c03730d
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccfb0fe00fb03e0cfb0c20f0b302c008302030b3c2
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf003c30f033c3f3cfcc0f300cc333c3ccff3
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 8935105217
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1ccc0f3000c30300cc0c01
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33023f370020c0b0cd3034f0d0334ccd
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf0fecff8033c0f833ec30b3c200fb33e
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3c0cf0f3cff3c3cc3f3cfcc00f
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 8935113217
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c013c040c10cc333000c303030c0f30
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c200fb002cc0b0c2c334ccd3034f0d0334fcd
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf3333ccc0f3cff80330cfb33ec3f8333
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30fcfccff3003f30f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 8935177217
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04f0103070c1ccc0f3000c30300cc0c01
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083fdcff4ffd03f70fd3f04c3d3cf4cfd
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe00cc0fec3f83fec0f833ec30b3c200fb33e
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c30f033c3cfcfccff303cf0f30fcc00f
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 8935185217
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc13f04f0103070c1ccc0f3000c30300cc0c01
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b302c3083c233f4ffd3cf40fdc3f7002
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fecff8033ccf80fe00fb03e0cfb0fe
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3fcc00fc3cc3f3cfcc30f
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 8935193217
noncomputable def c185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c1ccc0f3000c30300cc0c01
noncomputable def c185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23ff7002cc0b0fd30f4f3d03f4cfd
noncomputable def c185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c185tll c185tlr
noncomputable def c185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff80330ccf33e00fb03e0cfb0fe
noncomputable def c185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f0fcf3f33fcc30f
noncomputable def c185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c185trl c185trr
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tll_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tll.values = true := by
  decide +kernel
theorem c185tlr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tlr.values = true := by
  decide +kernel
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c185tll c185tlr (by decide +kernel) c185tll_closed c185tlr_closed
theorem c185trl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trl.values = true := by
  decide +kernel
theorem c185trr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185trr.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c185trl c185trr (by decide +kernel) c185trl_closed c185trr_closed
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 10215041217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30800203070c1c008301cc0700100c00013004f01
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3fcc00f033f0f30fcc033cf0803e03cf3f3
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 11495041217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0c100c0c010307002
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f300cc0f3c3cf3f3
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 15335041237
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0103043cccf30fcc03330cc00c000cc030ccc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f3c00803e00cc3f3
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 15335041497
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fc0fff0cfcff033303ccf0ff000f800c13000833fc000c3f03c0c0070033
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 21735057217
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004c010304ff000c03f0cfc0001
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc33700dcf04fc10034c0d
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb002cf34fcd000803e
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcff30ffc3f300cc0f3c3cf3f3
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
