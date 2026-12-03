import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c102M : Machine 4 := unpackMachine4 3585833467
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x112014aad14e48052ab453922936ca0044da4db2853936936ca00005a4d1004d620000c214e48000100000000004000448000100000029344000448a4db28
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x726a001a51489ac9a6945000926da4952a749b6925226a001a51400049a22010008000a495358da4d3585392db4aad13588a4d358000000088052a70002925
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18445314740) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226a000a329c9a80028ca4a9c00012692a70a4d49a4a9d6935268002000048a0008293522889549a674922540019d25c95000674972552699d240025a4d48a
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44b4d25575392d34955dc9536d26bb0112034955d4e480d255722540149aedc9500526bb726b26da32800000526930000db49a4c89536d26bb
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591306385610) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965695854917) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x49b66da4014ad268a4d934c00180010000), (unpackWindows 9 3 5 0x3935226a9539c95112a539202240020000), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18445314740) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591306385610) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965695854917) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 6145833467
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30343010037f3cf0f0f3c0007cc00300cc03c000003003c00fc00c3c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c33300cf033cccc0f20ccbf3200c830d3c37f0df0cbcf2
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 8705833467
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37c3c0004301030003c0000c00f000c3c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303fc32f03403230c80f2
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 9985833467
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010c040c00000c00f000c3c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f2f034032f0c8033
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 12545833467
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010c040c00000c00f000c3c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f2f034032f0c8033
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 15105833467
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010c040c00000c00f000c3c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0f2f034032f0c8033
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 17665833467
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d000430100340c00000c00f000c3c
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0f200c8c32f0c8033
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 22785833467
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f57c170aac011201426d133780d0aac7d5e0342ab1337c170aac0000b834401337800030800000000400044800010000002834401f578000318
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26fa9a0b83dabea682e0f66fa800683dabea001a0f48999a0b83d0008682e0940022e0b8250000000880400041a22010008000a094899800683d
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18456447412) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26fa9a0b7c2abea682df0a6fa80067c2abea0019f088999a0b7c2000828352280022e0d48a9beab82e0f6afaae0b83d0008000122889980027c2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d5f05c175d33780d05d77d5e034175d337c1705d7000105c1a4c04480d05cf9beab82df0aafaae0b7c200000141a4c044c1705cf
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591008937922) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591008938045) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20b800d000a0b834506ae0b341600180010000), (unpackWindows 8 3 5 0xabeb37d4899beaf4cde02240020000), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18456447412) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591008937922) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591008938045) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 3585833487
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f0f0c00c0f300c000000300000303c0c0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc070301f0c07c001cc3f00001c00040301
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c110tll c110tlr
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf303c0c0fc303cf033c00cfc0333c03fc0f2003cb00f2000cb000d0cc37330dc00c80033
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 2) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 4865833487
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c03c00333c0cfc032f00340032003c803010c3f000010030000000c00330000c0f0000d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 16385833487
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc004f0fcfc3f0000100300303c000003000cc00030fc
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcf033fc0ccf03ff00c800f200037c00d000c80033
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 17665833487
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cfc00043010300c3c0000c00f000cfc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3ff0c80f2f03403230c8033
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1128233207
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd00034c00d0f30730c1033073cc1003043001cc00730000000030000000430c1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0cc00330c0cc033300cf8003e300f8003203334cccd300c8c33e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 2411433207
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 3691433207
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 4971433207
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 6251433207
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 8811433207
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 10091433207
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 11371433207
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 12651433207
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f80c10037c000000c000004c0d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 15211433207
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 17771433207
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 22891433207
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3200f80c10037c000000c000004c0d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 25451433207
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0fbc3200c8c3200f8c0d0f0400d00040003003c000307c0d
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f03cc3f3fffbcfe0ff8ffe00ccc3f
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1134633207
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1003430d3300fc00000c003c00001
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3333ccccf30cf803300c833200f8c33
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1141033227
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c330c03300c0ccc00f00000300030000c0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03070c13307301c004c010c04f01
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2c3340320c3730d0337032
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033c0f833eccfb033
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1141033247
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034cc100340c10c073013c070c1
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf80f2c3c8032cc340cdc334332
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf0330cfb33e00ccc33
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1141033267
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d330400dc0340c10c073013c070c1
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3eccc80f2c3cb03203370cd00c8332
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf0330cfb33e00ccc33
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1141033287
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0c0f30033c00ff003f00003003c000000030000cc0030c0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d00c3433c10ff04000d0030430c10fc30000100c043cc1
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f8ccfe330f8c33e33cf8003e300f800f2000c80c32033c80c3e
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcccf33303ccccf3030cccc3333ff80033300ccc333
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1147433227
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c33300300ccc033300000000c0000c000c0c0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3400c1033043301000043001cc0073301
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c800f2303c8cccd00334c0cd033340032
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc3033000f8033e000cf3033
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1147433247
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc001fc0300001c0007300c0000030000c030f00c
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xdcc304f0c1fc307c0c10030700c13030430c1
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2f03c830f2cc3cb00f2000cb0032003c8c0f2
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cf0033300cfc03e000fb003e300f80033
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1147433267
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd0003400c103304c00dccc33300c0cc3330000000030000c0300001
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0cc00330c0cc0333000f80cf2333c800f2000c8c032303c8033e
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1157033227
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034c010007001f00700c3030c0000030000033c0c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033333bccec0cfcf2033b0f2c0c80f233cb0ce
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1160233227
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340323007c010037c0c0004c0000030003033001
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec338cf203cb0f2f3c8cce
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1163433227
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c800d3007c01c037c0c0004c0000030003033001
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033333bccec0cf00e033bcf2c3c8cf2003b0ce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1173033227
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3000f0033c0000c03300000000c0000c000cc00
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300400010c004300cccc0030c0cc3003c0c
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3230c340032300c8cc0d00034c00d03034030d
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00ce00cc8c332003c80033
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1176233227
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc00ce000ccc032300340032003c80301000043001cc00000003000030000c030000d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1179433227
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c003c00cf003300000000c0000c000cc00
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00400010c004300cccc0030c0cc3003c0c
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c80032300c8030d300340c0d33034c30d
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00ce00cc8c332003c80033
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1182633227
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x343301ccc043001ccc300001cc007300c33300300ccc000000030000300030300330c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccc03330cccc3033333380033cc0ccc0ce333c800ce303c80032300c800f2033c80cce
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1189033227
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340323007c010037c0c0004c0000030003033001
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f3f8033c0cc0fec3f8cf203cb0f2f3c8cfe
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1205033227
noncomputable def c143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70026a05478e2c0000208000046957582c00049a55d60b0738b000008080000000000800010b0000020000001a55d0801138b00000820
noncomputable def c143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11a55d3180461e0086a05449878021a815042de0086a05448b44021a815046110086a05449844021a815122de0086a054
noncomputable def c143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73465424420948) c143tlll c143tllr
noncomputable def c143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x49821a55e740042c869579d0048b21a55e7400460869579d0b7a00002166800780000259a0b4600002166861180000859a187a000021668
noncomputable def c143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61e38000868b5844e00021a2d2de38000868b401ce00021a2d0000157421004000055d3121100010000268b4b44e00021a2d
noncomputable def c143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 33793) c143tlrl c143tlrr
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79076740192) c143tll c143tlr
noncomputable def c143trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1261e00858e8110b7802163a0522de00858e811187802163a04461100858e810001c00963a0442d100858e8148b4402163a05261100858e81
noncomputable def c143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x126086957518048b21a55d460046086957518001269574b320001000002c28000469574b0a0000086957478010b21a55d46
noncomputable def c143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 161826562) c143trll c143trlr
noncomputable def c143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2695130122c869545e8011821a5517a01260869545e9878e00020b5a2d13800082d69844e00020b5a2de3800082d68010b21a5517a
noncomputable def c143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49878021a54ed22de0086953b11878021a54ed26110086953b10b44021a54ed22d10086953b11844021a54ec42de0086953b
noncomputable def c143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30073591099) c143trrl c143trrr
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1984274926426) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1439896137) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1a55d00868009a21a540008000080000), (unpackWindows 21 3 6 0x1261e1187922de10b78049800460001249844461148b4442d161e38b78e61138b44e00738048b0042c0007000100000), c143t⟩
theorem c143tlll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlll.values = true := by
  decide +kernel
theorem c143tllr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tllr.values = true := by
  decide +kernel
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73465424420948) c143tlll c143tllr (by decide +kernel) c143tlll_closed c143tllr_closed
theorem c143tlrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrl.values = true := by
  decide +kernel
theorem c143tlrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrr.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 33793) c143tlrl c143tlrr (by decide +kernel) c143tlrl_closed c143tlrr_closed
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79076740192) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trll.values = true := by
  decide +kernel
theorem c143trlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trlr.values = true := by
  decide +kernel
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 161826562) c143trll c143trlr (by decide +kernel) c143trll_closed c143trlr_closed
theorem c143trrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrl.values = true := by
  decide +kernel
theorem c143trrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrr.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30073591099) c143trrl c143trrr (by decide +kernel) c143trrl_closed c143trrr_closed
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1984274926426) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1439896137) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1208233227
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc00fe000ccc032300340032003c803c1000043001cc00000003000030000c030000d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1211433227
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330cc003300c00030003000c0c
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034c01f00400dff300010f333cc3f33001
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33cff8ffe33fbcfe0ffbffe
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1214633227
noncomputable def c146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3fb9b9efd323ee6e7bf4c3fa3b9efd323e8ee7bf4ce7a3b9efd30003e2bbf248b9a00014a0ee68000508000000004000468000100000fb9efc938e68000528
noncomputable def c146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3fb80563d523ee0158f543fa20563d523e88158f54e7a20563d523ee62bbf4ce7b98aefd339e8e2bbf4c3fa38aefd323e8e2bbf4c3fb98aefd300038058f54
noncomputable def c146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3981013663564) c146tlll c146tllr
noncomputable def c146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf47cac579b3dcf2b15e6cf47d5dcf9b3dcf5773e6c01fcac579b3d1f4f73e6cf73d3dcf9b3dcf000ab6001fc000ad83d1f000ab6001fd3dcf9b007f5773e6c
noncomputable def c146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe7b80559de40004f69382e7a20559de4fee01567798fb80559de400380567793fa20559de7d17000ac350008000b0d4077000ac35f71c002b0d63e88156779
noncomputable def c146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c146tlrl c146tlrr
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3980899225428) c146tll c146tlr
noncomputable def c146trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf73d5dcf71807f2b15dc6f73d3dcf71807f5773dc6f47d5dcf7180002b15d9e01fd3dcf7180004f73d9e00002c54e08002000068a00015dcf67bd1f4f73dc6
noncomputable def c146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fcac563cbd1f2b158f201fd5dce3cbd1f57738f2f73d5dce3c807f4f738f2f47d3dce3cbd17000a6daf73cac5771807700026daf71c0029b6bdcf4f738f2
noncomputable def c146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4200254758342) c146trll c146trlr
noncomputable def c146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfb9ee7ecfe8ee7b9fb3fb80562aee3ee0158abbe7b80562aecfe88158abb8fa20562aec0000058a930001b9ed20c00062bb483000e0562aef9e88158abb
noncomputable def c146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23ee62bb9fbe7b98aee7ee3e8e2bb9fbe7a38aee7ecfee62bb9fbe7b9b9ee7ec003e2bb9fbe7a3b9ee7ecfee6e7b9fb8fb9b9ee7ecfe8e2bb9fb
noncomputable def c146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2467708779003) c146trrl c146trrr
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4247499397362) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91657090) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x315dee7b02b0016158ad7739ee600280010000), (unpackWindows 15 3 5 0x1ee7bd1f00fee7b91f70fee73d18fa27f47dc77a2e01dc001c0020000), c146t⟩
theorem c146tlll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlll.values = true := by
  decide +kernel
theorem c146tllr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tllr.values = true := by
  decide +kernel
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3981013663564) c146tlll c146tllr (by decide +kernel) c146tlll_closed c146tllr_closed
theorem c146tlrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrl.values = true := by
  decide +kernel
theorem c146tlrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrr.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c146tlrl c146tlrr (by decide +kernel) c146tlrl_closed c146tlrr_closed
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3980899225428) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trll.values = true := by
  decide +kernel
theorem c146trlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trlr.values = true := by
  decide +kernel
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4200254758342) c146trll c146trlr (by decide +kernel) c146trll_closed c146trlr_closed
theorem c146trrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrl.values = true := by
  decide +kernel
theorem c146trrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrr.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2467708779003) c146trrl c146trrr (by decide +kernel) c146trrl_closed c146trrr_closed
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4247499397362) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91657090) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1153833247
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000d000cbc001c0004c00100034f00cfc030300c000003000cc0300001
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc033fc3c80033c00cc30f2cc3c8c0f2003cb00f2f03c8f0f2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1157033267
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c00400dc034c0cf03000c0000c00c030001
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1160233267
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c800dc034032f0300010000c003033001
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c338cce33cbcf2033bcce
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1163433267
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c034032c0c8001c004c0c0000c00f03000d
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cef3c800ec038cce
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1173033267
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300340c01000343c0ccc300300c00007330000c0033000f00000000c0033000cf00030c0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c330c0cc0c3300338c332003c80033330c8c032030c8c30d33034030d000c80332
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1176233267
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3033003c80032300c800ce00034000100c0730000000030000c030c00d
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1179433267
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034c00d0f03330c00c0300001ccc033c000cc0330000000030000f00030c0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc3c33000cc00f200338303300cc80c32330c8003200c34c30d300c8c332
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1182633267
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032003c8c00d00004000d000cb300c0cc3330000000030000c033330c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330c0cf303300ccc0cce3333800ce033c8ccf2303380033
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1189033267
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c800dc034032f0300010000c003033001
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c3f8cfe33cbcf203fbcfe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1205033267
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3003300ccc003c00000003000cc0033c00
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300340f010003430cc00f00300c0f0300001
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80c32330c8003233034030d30c34c032
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00fe00fc8c03e330f80033
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1208233267
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3033003c80032300c800fe00034000100f0730000000030000c030c00d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1211433267
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8032c00400dc037032
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3fbff20fcb3f23fcb03e
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfffe0ffb3fe3ff8033
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1214633267
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f200034c00d000c833cc0ff3330000000030000c0300001
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc303300fcc33f303ff8cffe003f8c0fe30ff80033
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 17793833387
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2433833427
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3713833427
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4993833427
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 6273833427
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8833833427
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 10113833427
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 11393833427
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12673833427
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15233833427
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 17793833427
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 21633833427
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0320034c0d03c8c3c0007c000000c000300301
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 24193833427
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 25473833427
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037ffc0004c0df3f3c3c33f3c000000c0030f0ffc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f30fc80330fcfc3f
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1157033447
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d00cbc01c004c010034c3cf0f003c0000c00c0f0001
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec338cf203cb0f2f3c8cce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1160233447
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc01003700df0f00010000c0030f3001
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1163433447
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2003700d00c8001c004c3c0000c00f0f3c01
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1173033447
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400013c004303c000003000cc000033c
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc30ce000cc00f2f00340032f00c8c00e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1176233447
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3003300ccc003c00000003000cc0033c00
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x34fc013cc040001cc0f03c3ccf0f0f001
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30cbc032030cbc30d03037cc0d00c340032
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccf033030cf30ce003cbc0f20c3380033
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1179433447
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xf90000284901f30149f692d01f30b49f692d000040000292d00000000022010000093d9691d01f300000292d00007149ecb503e60b7da4fb300000700052cbc000077b2d2ca400000000001000008b000001003e60b000001003e60b00a4fb3000007b49ecb50
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xf993ed27c30000000052793000f9000527c3000077da4f66601f30b49ec5da0000700a4f666000007b2d248300000b49eca1e01f300000058a00000149eca1e0000093d943820000065a493820000000a4f382000040000058a01f30149ec5da
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1071927355465) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xb49f6149f693d9693ed27b2d2000527da4f00a4fb49ec149ec0000200000), (unpackWindows 5 4 5 0xf901f30000070000400000), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 3) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 3) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 3) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1071927355465) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1189033447
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc01003700df0f00010000c0030f3001
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcfe00cf03303fb0fec3c8cf2f3c8cfe
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1208233447
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0034f0013cf04000d0c0f03f3c000003000cc0000001
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c3f800333c0cc0cf2000cbc032003cbc0fe
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0x3c3f00), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 3713833467
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4f03cfc0f0303c000003000fc003303c
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cbf00d000cb000d30007c00100034f00d
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c830f2cc3c8c0f2fc0c800f2c03cbc0f2
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03f300f3c03fc033000cf0033300cc300f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 6273833467
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d000400d3034c3c0000c00f003c3c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cc00f303fcf2f0c80f233c8033
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 8833833467
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0f0001003403c0000c00f000c3c
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f200c8c32f0c8033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 10113833467
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 12673833467
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 15233833467
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 17793833467
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0f230cbc3200cfc0d0034c0d30f00003003c000004032
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
