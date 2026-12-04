import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c820M : Machine 4 := unpackMachine4 718705277
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00e3fc83f2cfcbff203f40c1c304ccc00c0c30f3330fd
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 718705337
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30fc800e03040fd0ff430e
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 718705477
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0e00cfff2cfc8ff2003b0fdc3040fdf3f003030c0cfc03043f2
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 3278865217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f40fdc3f7cfd00f40c1c30400100c0c303004c3d
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00cf3ce3f3800fc33800e033b3f2c3c83f23fc83ce
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 4558865217
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f3803303f4cfd00c0c3003043f2
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 5838865217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e0f3803303f4cfd00c0c3003043f2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 9678865217
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cfdf3f40fdc304c3dc3f4f010c07301c00403030c000130040c1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f383cecf380330338ff200383f203cb0f2cfcb0ce
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 10958865217
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbcfdc3f4cfd0cc8cc1f3040c100c0c30c3040fd
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33ffcecf38fce00cc00ec038ff20fcb3f2ffc83ce
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 16078865217
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f2c3f4cfdf3f70c130f4c0100c0c3003040fd
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfce00cc03fc3383ce3fc800e033b3ce
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 17358865217
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3040fd00c0c3003070fd
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cf03303ff3ce0038c0e0f38fce
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 18638865217
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033f0ccc3fcf38fceffc800e0f3bfce
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 21198865217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c103f43f000c0c3003c00c1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 22478865217
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc3ce00380ce00cc0fd33f40c100c0c300f043f2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 1999025217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff3380330038ff2ffc8cce0fc80fdc3f40c100c0c30c3073f2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 3279025217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fd00c80c100c0c3000070c1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce00cfff20fcb3f23fc800e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 4559025217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3f403230cb0c100c0c3003040fd
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce00cc00ecfc8ff2ffc8cce
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 5839025217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff3380330038ff2ffc8cce0fc80fdc3f40c100c0c30c3073f2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 8399025217
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0038cce00cc0fd00c0c3003043f2
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 9679025217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fdc3f7032f0040c100c0c3030070c1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce00cfff20fcb3f23fc800e
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 10959025217
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03c3f20038cce03f4c3200c0c300307c32
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 12239025217
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd0fc8cfd03040fd0ff7cf03fc3c3000c0c3033c3ff0
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33cc330cccfce33383ce00ccf33
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 14799025217
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3380330038ff2ffc8cce0fc80fdc3f40c100c0c30c3073f2
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 16079025217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f70fdc0c80c100c0c3030070c1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00cfff20fcb3f23fc800e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 17359025217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0fd30cb0c100c0c3003040fd
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00cc00ecfc8ff2ffc8cce
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 18639025217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233f7cfdcfcb0c103f7c3000c0c3003070fd
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f30cfc3330fcfceff383ce333bccecf38033
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 21199025217
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f3800e33380330ff40c103f4cf000c0c303fc03f2
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 22479025217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3040fdc3f70c100c0c300304cc1
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00cf00e3fcbff20038cce
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 23759025217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cf2f3cb0c100c0c3003040fd
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338033c0cfc0e3fcbff20038cce
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 3279185217
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70c100f700100c0c30f0c00c1
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233c8032c3f4cfdf3f40f2
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c848tll c848tlr
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc0f30ccc0f033ffcecf38fce003b3f23fcbff20f38033
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 4559185217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf00ccccf0038ff2ffcb00e0fc80fdc3f40c100c0c30c3073f2
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 5839185217
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf0038ff2ffc80330fc80fdc3f40c100c0c30c3073f2
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 16079185217
noncomputable def c851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70c130f4c0100c0c30f0c00c1
noncomputable def c851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcb032c3f4cfdf3f43f2
noncomputable def c851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c851tll c851tlr
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff03f30cc03f03fffcecf38fcef3380cec338cce0f38033
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tll_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tll.values = true := by
  decide +kernel
theorem c851tlr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tlr.values = true := by
  decide +kernel
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c851tll c851tlr (by decide +kernel) c851tll_closed c851tlr_closed
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 17359185217
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03333ffc0effc800e00cf3f2c3f43f2c30403030c00c103f4ff2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 18639185217
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233f7cfdcfcb0c103f7c3000c0c3003070fd
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fc0ffc3fc033f0ccfce0f3b3ceff38c3f
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 3279505217
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd0fc000100c0c3003c00c1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03c83f200383ce
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 4559505217
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0320f040fd0fc003030c00f003043f2
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 5839505217
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f0fc83c103f43f000c0c30030400e
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 9679505217
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c040c10f043f000c0c3003c0001
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03c83f200383ce
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 10959505217
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc030f0033c03cf00ccc03f30000c030300f0c000f0
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c803fd03ff4003203f0400fd0ffc000c100f040cfd
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cce00f380fce000380c0e03cc803f203fc800ce
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf0333c03cf0303c030f00ccc0f330003c0f0f
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 12239505217
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c103f43f000c0c3033c0ff0
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 16079505217
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c130f40fd0fc0c0100c0c3033c00c1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03300fc0ff00380ce3ff70320fc83ce
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 18639505217
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd03f0400fd3c3f40ff0000c03030fc0c000c1
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033fcf380fce000cf33ce0003803ce0cf38f3ce
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff303ffc0ff0c3fff03f0c0ff303f3c0fc00ff
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 21199505217
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303f40c10f040f000c0c300fc03f2
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 22479505217
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f0fc83c103f43f000c0c30030400e
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 23759505217
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c103f43f000c0c3003043f2
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 3279665217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200f40fd0ff40c100c0c3000043c1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 4559665217
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f0fc80fd00c80c100c0c300f0400e
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 5839665217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03303383ce003c0fd0fc80c100c0c300f0400e
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 9679665217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83c103f430100c0c3000040c1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 12239665217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c103f4ff000c0c3033c00c1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 16079665217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fd33f43fd03f4fc130f70fd0f070c13304c0100c0c3003073c1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc3cecf3803f033800ec03b3f2c0c83f23fcb0ce
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 17359665217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f2cff70fd0ff4c323f043c1cf040c100c0c30c3040fd
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 18639665217
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc103070c100c0c30f0c03c1
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330cfc33cf38fce033b0ce0f3bfce
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 21199665217
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303f40c10f040f000c0c300fc03f2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 22479665217
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03303383ce00fc0fd0fc80c100c0c300f0400e
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 23759665217
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f0fc80fd03c80c100c0c300f0400e
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 719985237
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f400c13cf33f3ccc0307c0cc0cf33000c000c030303033333cc
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003303fcfc3f2c0fc8c3f20003b0ff3
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 719985337
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30fc800e03040fd0ff430e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 716953237
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff300cf0fd00383f3c307ccc030700c00c0c3033300fd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 717113257
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000800e00cfcf3
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 717273257
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf3c3f4002003bcf3
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 717433257
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000800e00cfcf3
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 717593257
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3000800e00cfcf3
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 717913257
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30703d03070c13304cccf330c3000c3030f033001
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f3c038033c3f40020038cf3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 718073257
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf3c3f4002003bcf3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 718233257
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c0080fdc30703dc3f7cccc007c0c00c0c3033300c1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcfc0e00cf00ef00800e303b033
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 718393257
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf3000800e00cfcf3
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 718713257
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300c800e00cfcf3
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 718873257
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4c0103070c13333ccc00c0c30f033001
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf300cb032003bcf3
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 719033257
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300cccf330cbc32003bcf3
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 719673257
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300c800e00cfcf3
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 719993257
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f300c800e00cccf3
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 716953277
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff300cc00ec0383f303f40c1c304ccc00c0c30f3330fd
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 716953337
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330c0c0c30f0c33c0ff000c0c303cc000c
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc00e03040fd0ff430e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 3276953397
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00380330fcc0c100c0c3033300fd
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 16076953397
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf3300c100c0c3033330c1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fcfccff3c0380330fcfff3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 10956953437
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cf3c0f0e3c3f4000e000cc30fc00307f030000c030303c0f000fd
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 4556953457
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc307c3d03f7cfc00c0c3033f00c1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f3c0380330fccff3
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 5836953457
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc307c3d03f7cfc00c0c3033f00c1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cff300cc3f3cfcfff3
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 8396953457
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1f3f00c1c304f3cfcf033c00c0c30ccf0cfc
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f33fcfff3c03803303f70fd00383f3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 9676953457
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33d00cf7033dfc30700c13c304f03dcc3f3f33c0c3f0333c000c03030cccf000c1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cff0fcc30cf00fccfcf3ff3cf03f3c33cf0033033cfc00ec03f4000e000cfccf3
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 12236953457
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf400c13c0f430fc000c030300ccc03cfc
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c030f0c33c0c33033f4000e000cc03f3
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 16076953457
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc00e00cc3f30307c3d00c0c3033f00fd
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 17356953457
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc307c3d03f7cfc00c0c3033f00c1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3f038033c0cf3f3
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 18636953457
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f4cfc00c0c30f0c00c1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f00cfc330fcccff
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 21196953457
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd03043c1f0f4cfc0ff00f000c0c300fc0ffc
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff00fc0ff33fc3ce00cc00e3ff7ffd03383f3
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 22476953457
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff00383fdfff403303f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 25036953457
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00cfffd00383f303f40c1f0f4cfc00c0c303ff3cfd
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 716953477
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033f0380330fcf0fdc3040fdf3f003030c0cfc030400e
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 10956953497
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3040fdc3f7cfc00c0c3033f00c1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cff3ffcc3f3f038033c0cf3f3
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 3276953537
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f040ffc00ff033fc0fff0303c003f003f0000c0303003fc030fc
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c0ff3003cc03f30033c03ce03f380ffd003f403fd000380033
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 16076953537
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40fc10c0f400fd0c3f003fc000c0303003fc000c1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00fcc00ff00ffc0fce0fff4000e00f380033
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 4556953577
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc3f303040fd00c0c3033f000e
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 16076953577
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc00e0f380330304c3d00c0c3033f00fd
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 17356953577
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fdc3f400ef3f00c100c0c3033f30c1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcfccff303ff033cf38fce00cc3f3
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 781769577
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1c3304ccc10c30400c1c03040cc1000f3033030cc03030000c0c03000cc03001
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3000cf030e30c3b00333003b00c200038c0020033700cd00308030e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 11021793217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002003803303040cd00c0c303004002
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 23821793217
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300203370cd30370c13304f0d3c04f30300433000c0c30ccc00c1
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03cc333cccf0f300cc30ecc3800e030b0c2c03b033
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 781809237
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c304f30003033000c0c30ccc300c
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c3b30e00cf0c2003b00203370cdcc0b00e
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 781809257
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30370c13304f013004301030700c3cc000c0cc0030c0c0c30ccc0001
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cc3330c3800ec03b30e0308302cc0800203370cdc00b0c2
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 781809277
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3304c0d0304c013c070c100333303cc0c3000c30300cc300c
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3cc3b00e0c38033c308302cc0800203370cdc00800e
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 781809297
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c304f30003033000c0c30ccc300c
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c3b30e00cf0c2003b00203370cdcc0b00e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 781809337
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f01c030c0103073303cc0c3000c30300cc000c
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf30ec03830e00cf302c30b0cd3c340cdc00800e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 781809357
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c13004001c004f0100333303cc0c3000c30300cc300c
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cc3330c3800ec03b30ecc0b0020c0b0cd3c340cd000b0c2
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 781809377
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3304c0d0304c013c070c100333303cc0c3000c30300cc300c
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3cc3b00e0c38033c308c02cc0800203370cdc00800e
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 781809397
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f30003800cd30008030e033043001003040330000c0303000030300d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 781809437
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c304f3000f033000c0c30ccc303c
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c3b30e00cf0c2003b00203370cdcc0b00e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 781809457
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c304f3000f033000c0c30ccc303c
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c3b30e00cf0c2003b00203370cdcc0b00e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 781809477
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034f0dc304f010304cc1c0f0f3000f033000c0c30ccc0c01
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cf30ec03830e00ccf02c308c02c337002cc0800e
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 781809497
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3f3000f303c0cc333000c0c30f0c0f30
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307f0103070c13007c01ccf0f3cfcf0f01
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2003bccdc00b30203370cdf034f0dfc34ccd
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f330cfc330c3b30e00cc333
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 781809557
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc130340c13004f01c304f3000f033000c0c30ccc303c
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30c3b30e00cf0c2003b00203370cdcc0b00e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 781809577
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0dc304cc13c0733c30040c1c0f0f3000f033000c0c30ccc033c
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3cc3b00e0c3803333080c2c30b00203370cdcc0800e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 781809597
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00f30003800cd30008030e033043001003040330000c03030000f0300d
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 781817217
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004f30000433000c303030c3330
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034cc100340c10c073013c070c1
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c933tll c933tlr
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0330ccc30e003b00ecc380c20c0b3020008f0d03370cdc00b0c2
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 781825217
noncomputable def c934tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010030433300c0043c01c30c0cc30000c03030030c03c30
noncomputable def c934tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc333400cdc03340ccd0c0343c0d3030430c10f304330d
noncomputable def c934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c934tll c934tlr
noncomputable def c934trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3038000ec0038c00e30c08c0c2330080302c0c08ccc2
noncomputable def c934trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc0333c0ccf00f3c00cc0c3333038c30e000cf0c33
noncomputable def c934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c934trl c934trr
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xccc00), c934t⟩
theorem c934tll_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tll.values = true := by
  decide +kernel
theorem c934tlr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tlr.values = true := by
  decide +kernel
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c934tll c934tlr (by decide +kernel) c934tll_closed c934tlr_closed
theorem c934trl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trl.values = true := by
  decide +kernel
theorem c934trr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934trr.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c934trl c934trr (by decide +kernel) c934trl_closed c934trr_closed
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 781833217
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30337c0cd00334f0c1fc30700cd0c30400c1c03073030000c030300c00730c1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc333330ccfc333ccccf003300ccfc00e00038c00e000cf0333
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 3341889217
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c10f0403d0fc000100c0c3003c0c01
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce000b00200383ce
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 4621889217
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0020f040fd300403030c03f00307002
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 5901889217
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033803303f40c10f043f000c0c303007002
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 11021889217
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd2a6d859ae08a4800020154f566e6aa000036166b822a6d859ae000219b9aa854f466e6aa08a98006690000000006008a48006690d2a60019a4000259b9aa8
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1150b373367a542cdccdd2a70b3750404500cdccd9e9403373348a980cdd41d2a6033750400037357110000000c80400042cd201011403372948a9c2cdd41
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3618912600577) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54f4d8594d800719b955654dd66c2ca953d00065360008d8594d800719b0b2a54dc66c2ca95320000302d2a6dcd5da549200003020008000143800759b0b2a
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3950b3619e6e542cd8679e9566c276c0e500cd8679b94033619c04519b09db9e9466c276c0450000483001d66e555953759b95569e94000266c04559b09db
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457899935062) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 595313514345) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x59b93372d85acd819b0859a03340030000), (unpackWindows 10 3 5 0x153d695322a6a9b80074f4a011445240020000), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3618912600577) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457899935062) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 595313514345) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 12301889217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fdcf04cc10f04fc10304ff030043f000c0c30cfc30c1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcccf0330ccc00fcf3b0ce0f3b00ec00800e0338033
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 17421889217
noncomputable def c941tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x766b9aa872a39ae6aa00075eb9aa872a37ae6aa22a8deb9aa8000866deaa1ca899b7aa8000000006008a480066908aa60019a422a899b7aa8
noncomputable def c941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54555cd73140e536f5cc55454dbd73140e55735cc50000dbd5c4404500cdba5229200008062a980002010000000c8040005735739
noncomputable def c941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381801298600) c941tll c941tlr
noncomputable def c941trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca8deb95568aa37ae5559ca899b75568aa266dd5580075eb955672a200194da2a8800653652480000c0953200003020008000143800719b7556
noncomputable def c941trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54555cd639c0e536f58e75454dbd639c0e557358e75454000266c0e500cd8df72a39ae555a2a8e6b95560114000120d51500cd8df
noncomputable def c941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986762070) c941trl c941trr
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746998733) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcd737ae4cdbd7356dea03340030000), (unpackWindows 10 3 5 0x22a9c55172a2003951501ca011445240020000), c941t⟩
theorem c941tll_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tll.values = true := by
  decide +kernel
theorem c941tlr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tlr.values = true := by
  decide +kernel
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381801298600) c941tll c941tlr (by decide +kernel) c941tll_closed c941tlr_closed
theorem c941trl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trl.values = true := by
  decide +kernel
theorem c941trr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trr.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986762070) c941trl c941trr (by decide +kernel) c941trl_closed c941trr_closed
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746998733) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 21261889217
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc0fd03043c10fc003030c00f03007002
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 22541889217
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303f40c10f043f000c0c303007002
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 2061897217
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003f00200380ce03043c100c0c3030040fd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 11021897217
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00fc00800e03383c103f4c0100c0c300304002
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 14861897217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00200380ce03043c100c0c3030040fd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 23821897217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4c3d3cf73c133043c13f040c13004f01ccc003030c03303cc30c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f00cc0cec3383330c3800ec0380c2c00b302c30b30e
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 3341905217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd00008303d03304003d003f400010c0040330000c0303003cc000c1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf000cc00f300fcc0f0e00338000e0030803c200c3803ce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 4621905217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c003300fcc0f0e00f08000e00f3830fd0330400fd0c00400300c0c00f3000304c002
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 5901905217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f40cc1003f43001000c0303003cc000c1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03f30003c03ce00f08000e03c380033
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 2) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 2) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 8461905217
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd300080cc10c0f400fd03cc03001000c0303000cc000c1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00f300fcc000f0033803ce00038030e03c380033
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 9741905217
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd00008303d003040cc1003f400010c0040330000c0303003cc00301
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf000cc00f300fcc0f0e00338000e0030803c200c3803ce
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 11021905217
noncomputable def c953tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30c3cc0cc300f0c033300c0c00c30000c30030300c30c30
noncomputable def c953tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330700c13030430c10cc043f010fcc030010f00400c1
noncomputable def c953tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53040) c953tlll c953tllr
noncomputable def c953tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfdc33f400fdc03f430fd0f0f4333d0f30433c10c0f43f3d
noncomputable def c953tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf02303080302c0c08c3020300b0c020000b000230008cc02
noncomputable def c953tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c953tlrl c953tlrr
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c953tll c953tlr
noncomputable def c953trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ec0c380c0ec3038cc0e0003b000e00f0b03c230f08c00e
noncomputable def c953trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cec0f380ccec3338ccce0033b00ce03c3b0f0e33c38c0ce
noncomputable def c953trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c953trll c953trlr
noncomputable def c953trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33cf0f33003cf00f300ccf0333c00cc0c33c30cc0f33
noncomputable def c953trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333f030f03c3f0f0f0303f0c0fc0fcc000fc003c030f
noncomputable def c953trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c953trrl c953trrr
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c953t⟩
theorem c953tlll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlll.values = true := by
  decide +kernel
theorem c953tllr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tllr.values = true := by
  decide +kernel
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53040) c953tlll c953tllr (by decide +kernel) c953tlll_closed c953tllr_closed
theorem c953tlrl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlrl.values = true := by
  decide +kernel
theorem c953tlrr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlrr.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c953tlrl c953tlrr (by decide +kernel) c953tlrl_closed c953tlrr_closed
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trll.values = true := by
  decide +kernel
theorem c953trlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trlr.values = true := by
  decide +kernel
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c953trll c953trlr (by decide +kernel) c953trll_closed c953trlr_closed
theorem c953trrl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trrl.values = true := by
  decide +kernel
theorem c953trrr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trrr.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c953trrl c953trrr (by decide +kernel) c953trrl_closed c953trrr_closed
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 12301905217
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c10fcc03001003070f30000c0303003cc0cf30
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfdc03f430fd033f43cc1033070cc13330400fd
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e300380f0ec3c38c3c23000803c2c0f08000e
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00fcf03f30033c0333c0f380033c00cf0333
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 16141905217
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03304303d003f43001000c0303003cc000c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000cc03f3000fc00ce00f08000e03c3803ce
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
