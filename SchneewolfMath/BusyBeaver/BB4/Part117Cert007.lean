import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c841M : Machine 4 := unpackMachine4 101353257
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf04c0cc0040f000c0c30c3c00c1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f0c803ec33403230c80fe
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 101513257
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c133070f03030c3000c303003c3001
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0fe300c30300fb03e03370cd00c80fe
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 101833257
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cd00c80fe
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 101993257
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c3001
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cd00c80fe
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 102153257
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0fc33f030300f000c303030c30f0
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0373c13f04cc1c0040c1c3043c1
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fcb3f23fc80f2c3373cd00cb0f2
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3fe03fb0fe0ff8c03
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 102313257
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c30400c30300f000c0c30c3c0001
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30c303cc0cf0300f80fe03370cd00cb0fe
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 99433277
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c0c
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cdc0080fe
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 99593277
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c0001
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f303c00803e03370cd00080fe
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 99753277
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c0c0c00c0c3003c00c1
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03ec334002c0080fe
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 99913277
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c0c0c00c0c3003c00c1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000c303cc0c0fec33700200fb0fe
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 100233277
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0c0cdc00803e30300c100c0c3003c03c1
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 100393277
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8303033700200f8c0103040f000c0c3030303c1
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 100553277
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8303c008c0200f80c10f040f000c0c3030300cd
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 100713277
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc103c30f000c303030c0c0c
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0fe300c30300fb03e03370cdc0080fe
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 101033277
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c0c
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cdc0c80fe
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 101193277
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0c00c0c3003c0c01
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e03370cdc0c80fe
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 101353277
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c1c3c0c0c00c0c3003c00c1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f0c803ec33703230c80fe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 101513277
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc103c30f000c303030c0c0c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f0fe300c30300fb03e03370cdc0c80fe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 101833277
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c10304ccc3f330c1cfc0cf00fc00f000c0c30c3c0c0c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03cffb0fe0ff8303c0fb03200f83cd03370cdcf340fe
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 101993277
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c0c0c00c0c3003c00c1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f30300fb03e03370cdc0c80fe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 102153277
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040cdc3043c1cf04c0c33300f000c0c30c3c00c1
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3fecff8303c0f80fec0c8cf200fb0fe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 102313277
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f0400cc0300f000c0c30c3c0c0c
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc3cc0cf03030c0fec3fb032c33403200f8303
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 99273297
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c0c
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0c0fe03370cd00fb0fe
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 2659273437
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3c03e0334ccd03f8c3c0307c3000c0c3003c03c1
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15459273437
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc1c304cc10f070f030f3c3000c0c3003c00c1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf03c0f80fec334ccd00fb0fe
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 99433457
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c3c00c0c3003c3c01
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf0300f80fe03370cdc00b0fe
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 99593457
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c3c00040f000c0c30c3c3c01
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303c00803e03370cd00080fe
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 99753457
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c3c00c0c3003c3c01
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303c00803e03370cd00080fe
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 99913457
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c3c00c0c3003c3c01
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0c0030c0f30300f80fe03370cdc00b0fe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 100393457
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0f0020f040cd00f8c01f0040f000c0c3030f00c1
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 100713457
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1f3070c133043c1f0070f030f0c3000c303003c00c1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0f03e03fb00203370cd00fb0fe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 101033457
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c0c3c00c0c3003c3c01
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf0300f80fe03370cdc0cb0fe
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 101193457
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07c0103070c1c3c0c3c00c0c3003c0c01
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303c0c803eff040cdc3340fe
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 101353457
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf04c3cf0040f000c0c30c3c00c1
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f0c803ec33703230c80fe
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 101513457
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf04cc103070c1f3070f030f0c3000c303003c3c01
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303c3f8c03cc0c03ec0fb0cdff040cdc0c80fe
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 101993457
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f304c3cf0040f000c0c30c3c00c1
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03c3f8303cc0c03ec0fb0cdff040cdc0c80fe
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 102313457
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c1f0040c10f0703c30f00f000c0c30c3c0c01
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3cc0cf03fc0c0fec3fb03203370cd00f8303
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 99433477
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f3070f030f0c3000c303003c00c1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03c3f8303cc0c03ec0fb0cdff040cdf0080fe
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 99593477
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c3c00040f000c0c30c3c3001
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f00803e03370cd00080fe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 99753477
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c1c3c0c3c00c0c3003c00c1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f00803ec334002c0080fe
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 99913477
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c1c3c0c3c00c0c3003c00c1
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf0303fb0fec337c0200fb003
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 100233477
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0c0cdf00803e30f00c100c0c3003c03c1
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 101193477
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c3c30040f000c0c30c3c3c01
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303f0c803e03370cdc0c80fe
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 101353477
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0c0cdf0c803e30f00c100c0c3003c03c1
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 101513477
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f07cc1c304cc10f070f030f0c3000c303003c00c1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f03e03fbc3203370cd00fb0fe
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 102153477
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f830303fbc3200f8cfe0f07c3c03040f000c0c3030f00cd
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 99273497
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f3070f030f0c3000c303003c00c1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f03e03fb0cdff040cd00fb0fe
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 163273217
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8303030403030c00cd
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 227433237
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80c100c0c3000300cd
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 227433257
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c002030803e00040c100c0c3000300cd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 227433277
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300080c200f80c100c0c3000300cd
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 227433297
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0c200f800303040cd00c0c300030002
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 227433397
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0c200f800303040cd00c0c300030002
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 227433437
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c200f80c100c0c3000f00cd
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 227433457
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c30b002030803e03340c1c30403c00c0c3030070cd
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 227433477
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370c1330403c00c303030c00c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c03e30080c2c30b03e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 227433497
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30300f80c2c308c03c3370c1033403c00c0c300307002
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 227433597
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e0c0c0c100c0c3000f00cd
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 227593217
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c002030803e030400d00c0c3000040cd
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 227753217
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303030803e030403030c00cd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1507913217
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e0c0c0cd00c0c3003040c2
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2787913217
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0c200f800303040cd00c0c300004002
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 4067913217
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c303033400200c0c3003040c2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 5347913217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c303033400200c0c3003040c2
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 7907913217
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e0c0c0cd00c0c3003040c2
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 9187913217
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303003c0c200f800303040cd00c0c300004002
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 10467913217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c303033400200c0c3003040c2
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 11747913217
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000c303033400200c0c3003040c2
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14307913217
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e0c0c0cd00c0c3003040c2
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 15587913217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3340c100c0c3030070c1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3033c0c003030b0c200f8303
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 16867913217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cd000b0c100c0c3003040cd
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3033c0f003c30803e000c303
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 18147913217
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c0c3003040cd
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3033c0cc03c30803e000c303
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21987913217
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e0c0c0cd00c0c3003040c2
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 23267913217
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e0c0c0cd00c0c3003040c2
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 24547913217
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c3003040c2
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 228233217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030f083cd030803e0304cf03fc033000c0c303cc00cd
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 229033237
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c03e03cb0f2c0f80cdc304cc13030030c0c0c3003070cd
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 229033257
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3c803203c803e03340c1c304c0c00c0c30c0070cd
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 229033277
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0300f80f2c3c8303c3370c10334c0c00c0c300307032
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 229033297
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30300f80f2c3cb003c3370c10334c0c00c0c300304032
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 229033457
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0c03e03cb0f20c0f0cdc3040cdf00403030c0c3c0307032
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 229033497
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c803e0c0f03203370cd030403030c0c3cc3040f2
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 1509193217
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c803e0c0cc0d00c0c3003040cd
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 2789193217
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304c0d0334c0100c0c3000040c1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcc0cf03003c03ec0c80f2c3c8303
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 4069193217
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3230340cdc3340c100c0c3030070c1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cf03003c30303cb0f200fb303
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 5349193217
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3230340cdc3340c100c0c3030070c1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcc0cf03003c00303cb0f200f8303
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 7909193217
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c803e0c0cc0d00c0c3003040cd
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 9189193217
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c130340cdc004c0100c0c3000040c1
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcc0cf03003c03ec0c80f2c3c8303
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 10469193217
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8c0d03370cdf0040c100c0c3030070c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cf03fc0c00f00f8303f0c80f2c3cb303
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 11749193217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc33403203070c100c0c303004c0d
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3033c0c00fc00cc03c3c803e000c303
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14309193217
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c803e0c0cc0d00c0c3003040cd
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 15589193217
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340c100c0c3030070c1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0300fc30303cb0f200fb303
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 16869193217
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c0d03370cdf0040c100c0c3030070c1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3c0ff0300fc30303cb0f200fb303
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 18149193217
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303230340cdc3340c100c0c3030070c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcf0300fc303c3c803e300f303
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21989193217
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c803e0c0cc0d00c0c3003040cd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 23269193217
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c803e0c0cc0d00c0c3003040cd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 24549193217
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c330340cd00c0c3003040f2
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2789353217
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3c0f200f8c3e03040cd00c0c30f0c0ccd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 4069353217
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3c0f200f8c3e03040cd00c0c30f0c0ccd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 5349353217
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c30f00f8c3e0c0c0cd3337c3000c0c3003040f2
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 7909353217
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334fff000304fcf03fcc0f0f03cfc0f3303f0c03330030c000300c0c0f0300f0c03f30
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00c0c030f0ccf80c3e0f0f83f3e000f800f2033c833cd033343ccd0ff34303e
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 9189353217
noncomputable def c942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9398e6555d56e639956555b98e6550000383a486555800381d0000e63a484085b98e6550216000e07400000032010008000e0750b38000180000000006000438000180aace0000601755800381d
noncomputable def c942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12a8e0e5b242ea38396caaba8e0e5b204aae6396c90bab98e5b2aaeae6396c80040e0e5b295560000e38085800038e5d560000e380090e0e6555d5638399565558e0e65500080000e38004398e5b2
noncomputable def c942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35850872405) c942tll c942tlr
noncomputable def c942trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12a80035c242ea000d70aaba80035c2002401c2ae97558070aba955601c2ae800400035c200250732ae9755c1ccaba95570732ae800931ccaba5d56c732aea555b1ccaba02170732ae80858070aba
noncomputable def c942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc73112c00041cc44baaea01c1cbc004007072f42ea01c1cbc12a807072faaeb0731cbc00441cc72f42eb0731cbeabab1cc72f0010c731cbd0bab1cc72f04aac731cbc12ac1cc72f
noncomputable def c942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 459795) c942trl c942trr
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35888351930) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c0707398e8398c7300018000), (unpackWindows 10 3 5 0x12ad57542ea004a555aeab021600200020000), c942t⟩
theorem c942tll_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tll.values = true := by
  decide +kernel
theorem c942tlr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tlr.values = true := by
  decide +kernel
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35850872405) c942tll c942tlr (by decide +kernel) c942tll_closed c942tlr_closed
theorem c942trl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942trl.values = true := by
  decide +kernel
theorem c942trr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942trr.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 459795) c942trl c942trr (by decide +kernel) c942trl_closed c942trr_closed
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35888351930) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 10469353217
noncomputable def c943tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbd236b5b436f4b5ad6d0dbd2000db40078b5b4cc805e2d6d33236f4806d6d001e236d33200788074cc805e201d33214f48000180000000006000448000180dbd200006001788db4cc8
noncomputable def c943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8e99a45000eda66916fb7b5ada25bede36b6894fb7b5ada25000e3a66914fb7806da25bede01b6894fb78003a250008000e8940a78003a25bede000e894fb78dada25
noncomputable def c943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c943tll c943tlr
noncomputable def c943trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ede36d1398fb7b5b44e601f6da65f4817d80037d201f63a65f48fb780744e6000f4cd37280000e92baa002e01d37280a7800048e00019a48e08002000048ebede000123800500037d2
noncomputable def c943trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17db5b493f00014cd257c17d8db493f05f601d24fc07d8db493f01f6d6d24fc000533491f001401d24fc00bb6928ee002e3a4a3b8003b6928ee000001d144c07d807493f
noncomputable def c943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954804462) c943trl c943trr
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3144260165) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda6474cd3346b6836d003a35ad1b5a01b40018000), (unpackWindows 10 3 5 0x17d80fb002f7dbcfb7814f0014001c0020000), c943t⟩
theorem c943tll_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tll.values = true := by
  decide +kernel
theorem c943tlr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tlr.values = true := by
  decide +kernel
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c943tll c943tlr (by decide +kernel) c943tll_closed c943tlr_closed
theorem c943trl_closed : every (GhostNGram.checkLocal c943M c943S 2) c943trl.values = true := by
  decide +kernel
theorem c943trr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943trr.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 2) c943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954804462) c943trl c943trr (by decide +kernel) c943trl_closed c943trr_closed
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 2) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3144260165) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 11749353217
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2135800038e9cd60000e38002000038e84d6000dc76735800371d02160000e3800000032010008000dc750b380001800000000060004380001809ace0000600085800371d
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ce637326c8008006e9b2002037326c81098dcc9b284e637326c8109b98c9b284e6e6326ca739b18c9b20426c6326ca139b18c9b20020e6326ca739b98c9b2
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2199439794) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2739806e62f0000c63210c109806e62f0000373208c004006e62f84e601b98be13980035ba9ce6000d6e800400035ba84e601ba6ca739806e9b20426000d6e8000006e413
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x84e6373193e7398dcc64f9ce6e63193c0080dcc64f0426373193c008398c64f0426e63193e139b18c64f0020c63193c109b18c64f9ce6c63193e139b98c64f
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60344387) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71270066610) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x370dcc7318c6300018000), (unpackWindows 10 3 5 0x2739c27304260042735c26b021600200020000), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2199439794) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60344387) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71270066610) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 15589353217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33040cdc3340c100c0c30f0c30c1
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcc0cf030cfcc3ec3c803ec0f8303
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 16869353217
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8ccdf3340c100c0c30f0c00cd
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3ef3c803e30f8303
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 18149353217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203370cd33340c100c0c30f0c30c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c0ccc30cfc30300fb03e30fb303
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 23269353217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3400c10033430cd3c3c0f3f0000c030303c0c0fff0
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0fcf8030300cfc303e003c80cf2000f8333e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 2) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 2) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 1509513217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f3033c0f03ec3c803e0c0f0cd33040cd0304030c0c0c30c3040f2
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 2789513217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c30c0070c1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3033c0cc0303cb0f200f8303
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 4069513217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc0cf03300f0f200f8303c0c80cdc3340c100c0c30c3040f2
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 5349513217
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0cd00cb0c100c0c3003040cd
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3033c0cc03c3c803ec00c303
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 9189513217
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c30400d00c0c30030700d
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0c0f3033c0f003c3c803e000cc03
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 10469513217
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e0c0c0cd00c0c3003040f2
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 11749513217
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032c0c80f2c3040cd00c0c3003070cd
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3c0c00fc03c303000f003300f303
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15589513217
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c30f0070c1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf03fc0c303c3c803e300f303
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 16869513217
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c337032f0cb0c100c0c3003040cd
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf03fc0c30300f8c03f00f303
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 18149513217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb0cdc0cb0c100c0c3003040cd
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf03fc0c30300f8c03f00f303
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21989513217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e0c0c0cd00c0c3003040f2
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 229833237
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3fc000cc0303f000c303030c33f0
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133073ccc330ccc0f30fcc
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc83cd3f040cdc3373cd
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3fec0f80fec3fb3fe
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 229833257
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc33f03fc30f000c0c3003c0cf0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0373c13f070c13f3300103043c1
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3343cdcf37032
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3fe03fb0fe0ff8c03
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 229833277
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc334fc103343c103070c1cf04ccc3fc0c0c0fc003030c0cf0cfc0fcc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f3030ff80fec3fb3fe00f83f2cfc80f2cf37032c3cb03e
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 229993237
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c130300c100c303030c30c1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f30300fb03ec3340f2c3c80fe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 229993257
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc1c0040c100c0c3030330c1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c3f8303cc0c03e00c80f2c3c80fe
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 229993277
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc103070c100c0c303030cc1
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0fe0c0f30300fb03ec0c80f2c3c80fe
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 229993297
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373c13f040cd03070c100c0c3030303c1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0c0fe03cb0f200fb0fe
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 229993457
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c304c3c00c0c30f004cc1
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03c3f8303cc0c03ec0f80f2c337032c3c80fe
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 229993497
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040cd0f073c13f070c13304c3c00c0c300307cc1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f03e03fb0f2c0c80f200fb0fe
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 230313237
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cc103370cd30300c100c303030c30c1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf030f0f3c3c3f830300fb03e03fb303
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 230313257
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80cdc334032c0040c100c0c3030330c1
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3cc0cf0303fb0fe0c0c0c3
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 230313277
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0cdc0c80f203070c100c0c3030300cd
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c30c0f303c0f80fec3f8f03
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 230313297
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f200fb0cd00c80f203070c100c0c3030300cd
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3cc0cf03c3fb0030c0c0c3
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 230313457
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c803ec33703203c80c1c304c3c00c0c30f0040cd
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f30c3c3cf0cf03fc0c30303fb0fecc0ccc3
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 230313497
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec0c80f2c3cb0c10334c3c00c0c3003070cd
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f30c3c3cf0cf03fc0c303c3fbc03cc0ccc3
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1571273217
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c0c30030403e
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 2851433217
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 2851593217
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 2851753217
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 2851913217
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c03e000c30303040cd00c0c300004002
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 2852233217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 2852393217
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 2852553217
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 2852713217
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c03e000c30303040cd00c0c300004002
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 2853033217
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004032
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 2853193217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3000040c1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c0c803e0c0cf03
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 2853353217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00ff0c803e0c0c0cd00c800100c0c300304c32
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 2853513217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cd00c80c100c0c3000070c1
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c00cc030c0cf03
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 2853993217
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004032
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 2854153217
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203343cd00c80c100c0c30000400d
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c300f80030c0c3c3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 2854313217
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004032
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 4131433217
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 4131593217
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 4131753217
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 4131913217
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c3033400200c0c30030403e
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 4132233217
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 4132393217
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4132553217
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 4132713217
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c3033400200c0c30030403e
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 4133033217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304032
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 4133193217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f30300f83033c0c03203370cd030403030c0c01c307032
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 4133353217
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003fc3200f8303033403200c0c300304c32
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 4133513217
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb0cd00cb0c100c0c3003040cd
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c00cc030c0cf03
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 4133993217
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304032
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 4134153217
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f03fc8003e00c0c0032003c800c1000c030300033403f2
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 4134313217
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304032
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 7971273217
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c0c30030403e
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 9251433217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 9251593217
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 9251753217
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 9252233217
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 9253033217
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004032
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 9253193217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c300004c01
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c0c803e0c0cf03
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 9253353217
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00ff0c803e0c0c0cd00c800100c0c300304c32
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 9253993217
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004032
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 10531433217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 10531593217
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c300004002
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 10531753217
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 10532233217
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304002
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 10533193217
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f30300f83033c0c03203370cd030403030c0c01c307032
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 10533353217
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003fc3200f8303033403200c0c300304c32
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 10533993217
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00f8303030c0cd00c0c300304032
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 14371273217
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c0c30030403e
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 15651433217
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307002
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 15651593217
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3000040c1
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00803e0c0cf03
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 15651753217
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f30300f83033c0c00203370cd030403030c0c01c307002
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 15651913217
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f303000c3033c0f00203370cd030403030c0c01c30403e
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 15652233217
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c303040cd00c0c303007002
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 15652393217
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c303040cd00c0c303007002
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 15652553217
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc0200f830303040cd00c0c303007002
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 15652713217
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cdc0080c100c0c3030070c1
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 15653033217
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 15653193217
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 15653353217
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c3030070c1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf0300f8303cc0ff03
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 15653513217
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03370cdc0c80c100c0c3030070c1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c00cc030c0cf03
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 15653833217
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc03c3000fc0f03000f803030030c03cd0c03400cd0c00400300c0c030f000304c032
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 15653993217
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334cc103340c100c0c3030070c1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f30300fb03e0c0cf03
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 15654313217
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340c100c0c3030070c1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c30c0f3033c0f0c3
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 16931433217
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334cc103340c100c303030c30c1
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f30300fb03e0c0cf03
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 16931593217
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033700100c0c3000040c1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303300803e0c0cf03
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 16931753217
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f30300f83033c0f002c334002c30403030c00c10334c02
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 16931913217
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0c3c30f303c00c3033c0c03ec334c02c30403030c00c10334003
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 16932393217
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc03e000c30300340cd00c0c300304c02
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 16932553217
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c300304c02
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 16932713217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c300304c02
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 16933193217
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040cdc337c0100c0c3030040c1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf0300f8303cc0ff03
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 16933353217
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c30334c3200c0c300307c32
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 16933513217
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c334c3200fb0c100c0c3003040cd
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30cf03f00c303cc0ff03
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 16933993217
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c300304c32
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 22051273217
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c0c30030403e
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 23331753217
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f8303030c0cd00c0c3003040c2
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 23332233217
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080c103343cd3cc0cf000c0c300cc0ff0
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c300f833e0c0c3c3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 23333353217
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd0ff3400c10033430cd3c3c0f3f0000c030303c0c0fff0
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc00c3000fc033f0ccf83f3e033c8003e0c0f80303
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 419273217
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0c0c0cd0f3403e33c0ff000c0c303cc00c1
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 483433237
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc010304001cf30fccc0070cc3330f0c0c3330c03303cc
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b30200083cdcf37002033400dc0373c133043c13f070cd
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03000f0030c0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 483433257
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04301cc040c1000700133303cc3f30c01
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1055tll c1055tlr
noncomputable def c1055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302cf34002c0080cdc33430d003700dcc343cd
noncomputable def c1055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c30303f83fe0f0803e0cf8003
noncomputable def c1055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1055trl c1055trr
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055trl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trl.values = true := by
  decide +kernel
theorem c1055trr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trr.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1055trl c1055trr (by decide +kernel) c1055trl_closed c1055trr_closed
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 483433277
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c3fc000c30300f033c033000c0c303cc03f0
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3043c1cf070013004fcc33303cc00040c1
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0803e030b0c20f0b0020c0b3cdc3343cd000b302
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c00cc030c0c3fecff80fe0cfb33ec3f8003
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
