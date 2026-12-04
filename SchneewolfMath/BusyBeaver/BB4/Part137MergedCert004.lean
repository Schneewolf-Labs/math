import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3714M : Machine 4 := unpackMachine4 9022971597
noncomputable def c3714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c0cf0f3c3ff0
noncomputable def c3714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff7f3d030433d3cf43fd
noncomputable def c3714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3714tll c3714tlr
noncomputable def c3714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf32f0c83323cc8cf2
noncomputable def c3714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffcfbcfefffbccf
noncomputable def c3714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3714trl c3714trr
noncomputable def c3714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3714tl c3714tr
noncomputable def c3714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3714t⟩
theorem c3714tll_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tll.values = true := by
  decide +kernel
theorem c3714tlr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tlr.values = true := by
  decide +kernel
theorem c3714tl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3714tll c3714tlr (by decide +kernel) c3714tll_closed c3714tlr_closed
theorem c3714trl_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714trl.values = true := by
  decide +kernel
theorem c3714trr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714trr.values = true := by
  decide +kernel
theorem c3714tr_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3714trl c3714trr (by decide +kernel) c3714trl_closed c3714trr_closed
theorem c3714t_closed : every (GhostNGram.checkLocal c3714M c3714S 1) c3714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3714tl c3714tr (by decide +kernel) c3714tl_closed c3714tr_closed
noncomputable def c3714 : VerifiedNonhalting4 := ⟨c3714M,
  GhostNGram.check_neverHalts c3714M c3714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3714t_closed)⟩
noncomputable def c3715M : Machine 4 := unpackMachine4 9406979217
noncomputable def c3715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccff0f833efcf833d0cc80c100c03303304cf2
noncomputable def c3715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3715t⟩
theorem c3715t_closed : every (GhostNGram.checkLocal c3715M c3715S 1) c3715t.values = true := by
  decide +kernel
noncomputable def c3715 : VerifiedNonhalting4 := ⟨c3715M,
  GhostNGram.check_neverHalts c3715M c3715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3715t_closed)⟩
noncomputable def c3716M : Machine 4 := unpackMachine4 10046979217
noncomputable def c3716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f0433d0cc8cc100c03f003043c1
noncomputable def c3716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fcfef0f833efcfbffe
noncomputable def c3716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3716tl c3716tr
noncomputable def c3716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3716t⟩
theorem c3716tl_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716tl.values = true := by
  decide +kernel
theorem c3716tr_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716tr.values = true := by
  decide +kernel
theorem c3716t_closed : every (GhostNGram.checkLocal c3716M c3716S 1) c3716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3716tl c3716tr (by decide +kernel) c3716tl_closed c3716tr_closed
noncomputable def c3716 : VerifiedNonhalting4 := ⟨c3716M,
  GhostNGram.check_neverHalts c3716M c3716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3716t_closed)⟩
noncomputable def c3717M : Machine 4 := unpackMachine4 9022987217
noncomputable def c3717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf33cbc3e0cf40300304332
noncomputable def c3717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3717t⟩
theorem c3717t_closed : every (GhostNGram.checkLocal c3717M c3717S 1) c3717t.values = true := by
  decide +kernel
noncomputable def c3717 : VerifiedNonhalting4 := ⟨c3717M,
  GhostNGram.check_neverHalts c3717M c3717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3717t_closed)⟩
noncomputable def c3718M : Machine 4 := unpackMachine4 9023011217
noncomputable def c3718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3fbc3efcfbffe33c833d0cc80c100c00f00f04ff2
noncomputable def c3718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3718t⟩
theorem c3718t_closed : every (GhostNGram.checkLocal c3718M c3718S 1) c3718t.values = true := by
  decide +kernel
noncomputable def c3718 : VerifiedNonhalting4 := ⟨c3718M,
  GhostNGram.check_neverHalts c3718M c3718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3718t_closed)⟩
noncomputable def c3719M : Machine 4 := unpackMachine4 9023019217
noncomputable def c3719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf833200c00c10cf4cf2
noncomputable def c3719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3719t⟩
theorem c3719t_closed : every (GhostNGram.checkLocal c3719M c3719S 1) c3719t.values = true := by
  decide +kernel
noncomputable def c3719 : VerifiedNonhalting4 := ⟨c3719M,
  GhostNGram.check_neverHalts c3719M c3719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3719t_closed)⟩
noncomputable def c3720M : Machine 4 := unpackMachine4 9407027217
noncomputable def c3720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c80f233c8f32f0c8332fcc80323cf7f3d03040300cc03010cf4c32
noncomputable def c3720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0f0c0cff33fcfe03f8cfe3cfbff230fbc3efcfbffe
noncomputable def c3720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3720tl c3720tr
noncomputable def c3720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3720t⟩
theorem c3720tl_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tl.values = true := by
  decide +kernel
theorem c3720tr_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720tr.values = true := by
  decide +kernel
theorem c3720t_closed : every (GhostNGram.checkLocal c3720M c3720S 1) c3720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3720tl c3720tr (by decide +kernel) c3720tl_closed c3720tr_closed
noncomputable def c3720 : VerifiedNonhalting4 := ⟨c3720M,
  GhostNGram.check_neverHalts c3720M c3720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3720t_closed)⟩
noncomputable def c3721M : Machine 4 := unpackMachine4 10047027217
noncomputable def c3721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf40c100c03f00c043c1
noncomputable def c3721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f3230cbc320ccbf32
noncomputable def c3721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3721tll c3721tlr
noncomputable def c3721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcc0cff33fcfe03f8cfe3cfbff230fbc3efcfbffe
noncomputable def c3721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3721tl c3721tr
noncomputable def c3721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3721t⟩
theorem c3721tll_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721tll.values = true := by
  decide +kernel
theorem c3721tlr_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721tlr.values = true := by
  decide +kernel
theorem c3721tl_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3721tll c3721tlr (by decide +kernel) c3721tll_closed c3721tlr_closed
theorem c3721tr_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721tr.values = true := by
  decide +kernel
theorem c3721t_closed : every (GhostNGram.checkLocal c3721M c3721S 1) c3721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3721tl c3721tr (by decide +kernel) c3721tl_closed c3721tr_closed
noncomputable def c3721 : VerifiedNonhalting4 := ⟨c3721M,
  GhostNGram.check_neverHalts c3721M c3721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3721t_closed)⟩
noncomputable def c3722M : Machine 4 := unpackMachine4 9407035217
noncomputable def c3722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3efcf80c30cf433200c03300304cf2
noncomputable def c3722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3722t⟩
theorem c3722t_closed : every (GhostNGram.checkLocal c3722M c3722S 1) c3722t.values = true := by
  decide +kernel
noncomputable def c3722 : VerifiedNonhalting4 := ⟨c3722M,
  GhostNGram.check_neverHalts c3722M c3722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3722t_closed)⟩
noncomputable def c3723M : Machine 4 := unpackMachine4 10047035217
noncomputable def c3723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3fbc3efcfbffe33c833d0cc80c100c03f00f04ff2
noncomputable def c3723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3723t⟩
theorem c3723t_closed : every (GhostNGram.checkLocal c3723M c3723S 1) c3723t.values = true := by
  decide +kernel
noncomputable def c3723 : VerifiedNonhalting4 := ⟨c3723M,
  GhostNGram.check_neverHalts c3723M c3723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3723t_closed)⟩
noncomputable def c3724M : Machine 4 := unpackMachine4 10366883257
noncomputable def c3724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc32000430100c000c0c300c1
noncomputable def c3724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccf0cf8f3e33cbcf2f0fbf3e
noncomputable def c3724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3724tl c3724tr
noncomputable def c3724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3724t⟩
theorem c3724tl_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724tl.values = true := by
  decide +kernel
theorem c3724tr_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724tr.values = true := by
  decide +kernel
theorem c3724t_closed : every (GhostNGram.checkLocal c3724M c3724S 1) c3724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3724tl c3724tr (by decide +kernel) c3724tl_closed c3724tr_closed
noncomputable def c3724 : VerifiedNonhalting4 := ⟨c3724M,
  GhostNGram.check_neverHalts c3724M c3724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3724t_closed)⟩
noncomputable def c3725M : Machine 4 := unpackMachine4 10366883337
noncomputable def c3725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e030433200c000c0c30cf2
noncomputable def c3725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3725t⟩
theorem c3725t_closed : every (GhostNGram.checkLocal c3725M c3725S 1) c3725t.values = true := by
  decide +kernel
noncomputable def c3725 : VerifiedNonhalting4 := ⟨c3725M,
  GhostNGram.check_neverHalts c3725M c3725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3725t_closed)⟩
noncomputable def c3726M : Machine 4 := unpackMachine4 10366883457
noncomputable def c3726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf80c3f0f8cf200f833e3304f01030433c00c003c3004332
noncomputable def c3726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3726t⟩
theorem c3726t_closed : every (GhostNGram.checkLocal c3726M c3726S 1) c3726t.values = true := by
  decide +kernel
noncomputable def c3726 : VerifiedNonhalting4 := ⟨c3726M,
  GhostNGram.check_neverHalts c3726M c3726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3726t_closed)⟩
noncomputable def c3727M : Machine 4 := unpackMachine4 10366883537
noncomputable def c3727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc833c00c00f000f00c1
noncomputable def c3727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0c3333fcfef0f833efcfbffe
noncomputable def c3727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3727tl c3727tr
noncomputable def c3727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3727t⟩
theorem c3727tl_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tl.values = true := by
  decide +kernel
theorem c3727tr_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727tr.values = true := by
  decide +kernel
theorem c3727t_closed : every (GhostNGram.checkLocal c3727M c3727S 1) c3727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3727tl c3727tr (by decide +kernel) c3727tl_closed c3727tr_closed
noncomputable def c3727 : VerifiedNonhalting4 := ⟨c3727M,
  GhostNGram.check_neverHalts c3727M c3727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3727t_closed)⟩
noncomputable def c3728M : Machine 4 := unpackMachine4 10430891217
noncomputable def c3728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f0400d0c343f000c033003c00c1
noncomputable def c3728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80c3333ff3e3fcbc3e0cfbcfe
noncomputable def c3728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3728tl c3728tr
noncomputable def c3728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3728t⟩
theorem c3728tl_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tl.values = true := by
  decide +kernel
theorem c3728tr_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728tr.values = true := by
  decide +kernel
theorem c3728t_closed : every (GhostNGram.checkLocal c3728M c3728S 1) c3728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3728tl c3728tr (by decide +kernel) c3728tl_closed c3728tr_closed
noncomputable def c3728 : VerifiedNonhalting4 := ⟨c3728M,
  GhostNGram.check_neverHalts c3728M c3728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3728t_closed)⟩
noncomputable def c3729M : Machine 4 := unpackMachine4 10430931217
noncomputable def c3729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333fc3e0cfbf3e0c3433200c00c10034cf2
noncomputable def c3729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3729t⟩
theorem c3729t_closed : every (GhostNGram.checkLocal c3729M c3729S 1) c3729t.values = true := by
  decide +kernel
noncomputable def c3729 : VerifiedNonhalting4 := ⟨c3729M,
  GhostNGram.check_neverHalts c3729M c3729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3729t_closed)⟩
noncomputable def c3730M : Machine 4 := unpackMachine4 10431011217
noncomputable def c3730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833d0cc83c100c00f0030403d
noncomputable def c3730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0c3333fcfef0f833efcfbffe
noncomputable def c3730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3730tl c3730tr
noncomputable def c3730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3730t⟩
theorem c3730tl_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tl.values = true := by
  decide +kernel
theorem c3730tr_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730tr.values = true := by
  decide +kernel
theorem c3730t_closed : every (GhostNGram.checkLocal c3730M c3730S 1) c3730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3730tl c3730tr (by decide +kernel) c3730tl_closed c3730tr_closed
noncomputable def c3730 : VerifiedNonhalting4 := ⟨c3730M,
  GhostNGram.check_neverHalts c3730M c3730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3730t_closed)⟩
noncomputable def c3731M : Machine 4 := unpackMachine4 10686883217
noncomputable def c3731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33efcf80c30cc8cf200c03300307c3e
noncomputable def c3731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3731t⟩
theorem c3731t_closed : every (GhostNGram.checkLocal c3731M c3731S 1) c3731t.values = true := by
  decide +kernel
noncomputable def c3731 : VerifiedNonhalting4 := ⟨c3731M,
  GhostNGram.check_neverHalts c3731M c3731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3731t_closed)⟩
noncomputable def c3732M : Machine 4 := unpackMachine4 10750883217
noncomputable def c3732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32f0c83323cc803200c03010304c32
noncomputable def c3732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf030c0cf333cf3ef3cbc3e0cfbf3e
noncomputable def c3732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3732tl c3732tr
noncomputable def c3732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3732t⟩
theorem c3732tl_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tl.values = true := by
  decide +kernel
theorem c3732tr_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732tr.values = true := by
  decide +kernel
theorem c3732t_closed : every (GhostNGram.checkLocal c3732M c3732S 1) c3732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3732tl c3732tr (by decide +kernel) c3732tl_closed c3732tr_closed
noncomputable def c3732 : VerifiedNonhalting4 := ⟨c3732M,
  GhostNGram.check_neverHalts c3732M c3732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3732t_closed)⟩
noncomputable def c3733M : Machine 4 := unpackMachine4 11006883257
noncomputable def c3733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323ccb0c130cbc32c00730100c0c0c3c300c1
noncomputable def c3733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccf0cf8f3e33cbcf2f0fbf3e
noncomputable def c3733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3733tl c3733tr
noncomputable def c3733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3733t⟩
theorem c3733tl_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tl.values = true := by
  decide +kernel
theorem c3733tr_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733tr.values = true := by
  decide +kernel
theorem c3733t_closed : every (GhostNGram.checkLocal c3733M c3733S 1) c3733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3733tl c3733tr (by decide +kernel) c3733tl_closed c3733tr_closed
noncomputable def c3733 : VerifiedNonhalting4 := ⟨c3733M,
  GhostNGram.check_neverHalts c3733M c3733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3733t_closed)⟩
noncomputable def c3734M : Machine 4 := unpackMachine4 11006883337
noncomputable def c3734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccff0f833efcf80c10cc8c0c00c000c3c30cf2
noncomputable def c3734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3734t⟩
theorem c3734t_closed : every (GhostNGram.checkLocal c3734M c3734S 1) c3734t.values = true := by
  decide +kernel
noncomputable def c3734 : VerifiedNonhalting4 := ⟨c3734M,
  GhostNGram.check_neverHalts c3734M c3734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3734t_closed)⟩
noncomputable def c3735M : Machine 4 := unpackMachine4 11006883457
noncomputable def c3735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c1f307c0100c0c3c3cf3f01
noncomputable def c3735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3033cf3e30fbc3e0cfbf3e
noncomputable def c3735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3735tl c3735tr
noncomputable def c3735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3735t⟩
theorem c3735tl_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tl.values = true := by
  decide +kernel
theorem c3735tr_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735tr.values = true := by
  decide +kernel
theorem c3735t_closed : every (GhostNGram.checkLocal c3735M c3735S 1) c3735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3735tl c3735tr (by decide +kernel) c3735tl_closed c3735tr_closed
noncomputable def c3735 : VerifiedNonhalting4 := ⟨c3735M,
  GhostNGram.check_neverHalts c3735M c3735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3735t_closed)⟩
noncomputable def c3736M : Machine 4 := unpackMachine4 11006883537
noncomputable def c3736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc8f3c00c03f030f00fc
noncomputable def c3736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fcfef0f833efcfbffe
noncomputable def c3736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3736tl c3736tr
noncomputable def c3736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3736t⟩
theorem c3736tl_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tl.values = true := by
  decide +kernel
theorem c3736tr_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736tr.values = true := by
  decide +kernel
theorem c3736t_closed : every (GhostNGram.checkLocal c3736M c3736S 1) c3736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3736tl c3736tr (by decide +kernel) c3736tl_closed c3736tr_closed
noncomputable def c3736 : VerifiedNonhalting4 := ⟨c3736M,
  GhostNGram.check_neverHalts c3736M c3736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3736t_closed)⟩
noncomputable def c3737M : Machine 4 := unpackMachine4 11070891217
noncomputable def c3737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34cc13f04c0dc3c33f000c3030ccc00c1
noncomputable def c3737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccf0cfbf3e33c8ff2f0fbcfe
noncomputable def c3737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3737tl c3737tr
noncomputable def c3737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3737t⟩
theorem c3737tl_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tl.values = true := by
  decide +kernel
theorem c3737tr_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737tr.values = true := by
  decide +kernel
theorem c3737t_closed : every (GhostNGram.checkLocal c3737M c3737S 1) c3737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3737tl c3737tr (by decide +kernel) c3737tl_closed c3737tr_closed
noncomputable def c3737 : VerifiedNonhalting4 := ⟨c3737M,
  GhostNGram.check_neverHalts c3737M c3737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3737t_closed)⟩
noncomputable def c3738M : Machine 4 := unpackMachine4 11326883217
noncomputable def c3738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3f833efcfbffe3fc833233c80c100c03f00f07c3e
noncomputable def c3738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3738t⟩
theorem c3738t_closed : every (GhostNGram.checkLocal c3738M c3738S 1) c3738t.values = true := by
  decide +kernel
noncomputable def c3738 : VerifiedNonhalting4 := ⟨c3738M,
  GhostNGram.check_neverHalts c3738M c3738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3738t_closed)⟩
noncomputable def c3739M : Machine 4 := unpackMachine4 11390883217
noncomputable def c3739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcffffbf3ef3f80f3f0f8cf23fc83c100c00c10cc833e
noncomputable def c3739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3739t⟩
theorem c3739t_closed : every (GhostNGram.checkLocal c3739M c3739S 1) c3739t.values = true := by
  decide +kernel
noncomputable def c3739 : VerifiedNonhalting4 := ⟨c3739M,
  GhostNGram.check_neverHalts c3739M c3739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3739t_closed)⟩
noncomputable def c3740M : Machine 4 := unpackMachine4 11646883217
noncomputable def c3740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3e000c30f0cc8cf200c03300307c3e
noncomputable def c3740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3740t⟩
theorem c3740t_closed : every (GhostNGram.checkLocal c3740M c3740S 1) c3740t.values = true := by
  decide +kernel
noncomputable def c3740 : VerifiedNonhalting4 := ⟨c3740M,
  GhostNGram.check_neverHalts c3740M c3740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3740t_closed)⟩
noncomputable def c3741M : Machine 4 := unpackMachine4 11966883217
noncomputable def c3741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80030c3ccf200c00c10ccbc3e
noncomputable def c3741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3741t⟩
theorem c3741t_closed : every (GhostNGram.checkLocal c3741M c3741S 1) c3741t.values = true := by
  decide +kernel
noncomputable def c3741 : VerifiedNonhalting4 := ⟨c3741M,
  GhostNGram.check_neverHalts c3741M c3741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3741t_closed)⟩
noncomputable def c3742M : Machine 4 := unpackMachine4 12030883217
noncomputable def c3742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c83323ccbf3200c8c3200c00010307c32
noncomputable def c3742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0ffcf8003003c30f
noncomputable def c3742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3742tl c3742tr
noncomputable def c3742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3742t⟩
theorem c3742tl_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tl.values = true := by
  decide +kernel
theorem c3742tr_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742tr.values = true := by
  decide +kernel
theorem c3742t_closed : every (GhostNGram.checkLocal c3742M c3742S 1) c3742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3742tl c3742tr (by decide +kernel) c3742tl_closed c3742tr_closed
noncomputable def c3742 : VerifiedNonhalting4 := ⟨c3742M,
  GhostNGram.check_neverHalts c3742M c3742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3742t_closed)⟩
noncomputable def c3743M : Machine 4 := unpackMachine4 12286931217
noncomputable def c3743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333ff3e33cbc3e00cc0c1033433000c0c303cc0332
noncomputable def c3743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3743t⟩
theorem c3743t_closed : every (GhostNGram.checkLocal c3743M c3743S 1) c3743t.values = true := by
  decide +kernel
noncomputable def c3743 : VerifiedNonhalting4 := ⟨c3743M,
  GhostNGram.check_neverHalts c3743M c3743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3743t_closed)⟩
noncomputable def c3744M : Machine 4 := unpackMachine4 12286939217
noncomputable def c3744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320cc80c10334f3000c0c300c04032
noncomputable def c3744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0c3cf0ffc3c00f303ff3ef3cbc3e00cfc0f
noncomputable def c3744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3744tl c3744tr
noncomputable def c3744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3744t⟩
theorem c3744tl_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tl.values = true := by
  decide +kernel
theorem c3744tr_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744tr.values = true := by
  decide +kernel
theorem c3744t_closed : every (GhostNGram.checkLocal c3744M c3744S 1) c3744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3744tl c3744tr (by decide +kernel) c3744tl_closed c3744tr_closed
noncomputable def c3744 : VerifiedNonhalting4 := ⟨c3744M,
  GhostNGram.check_neverHalts c3744M c3744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3744t_closed)⟩
noncomputable def c3745M : Machine 4 := unpackMachine4 12286947217
noncomputable def c3745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccff0fbf3e00cc0cd0cc8f3000c0c300304cf2
noncomputable def c3745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3745t⟩
theorem c3745t_closed : every (GhostNGram.checkLocal c3745M c3745S 1) c3745t.values = true := by
  decide +kernel
noncomputable def c3745 : VerifiedNonhalting4 := ⟨c3745M,
  GhostNGram.check_neverHalts c3745M c3745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3745t_closed)⟩
noncomputable def c3746M : Machine 4 := unpackMachine4 12286979217
noncomputable def c3746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8cfd0ff7f3df0f4f3d03f7cc1fc040c133c003030c0f30f004c3d
noncomputable def c3746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0330cccf3e30fbc3efcf8c0f
noncomputable def c3746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3746tl c3746tr
noncomputable def c3746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3746t⟩
theorem c3746tl_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tl.values = true := by
  decide +kernel
theorem c3746tr_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746tr.values = true := by
  decide +kernel
theorem c3746t_closed : every (GhostNGram.checkLocal c3746M c3746S 1) c3746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3746tl c3746tr (by decide +kernel) c3746tl_closed c3746tr_closed
noncomputable def c3746 : VerifiedNonhalting4 := ⟨c3746M,
  GhostNGram.check_neverHalts c3746M c3746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3746t_closed)⟩
noncomputable def c3747M : Machine 4 := unpackMachine4 12287011217
noncomputable def c3747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f040fd0cc83f000c0c303cc00c1
noncomputable def c3747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fffef0fbf3ef3f8033
noncomputable def c3747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3747tl c3747tr
noncomputable def c3747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3747t⟩
theorem c3747tl_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tl.values = true := by
  decide +kernel
theorem c3747tr_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747tr.values = true := by
  decide +kernel
theorem c3747t_closed : every (GhostNGram.checkLocal c3747M c3747S 1) c3747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3747tl c3747tr (by decide +kernel) c3747tl_closed c3747tr_closed
noncomputable def c3747 : VerifiedNonhalting4 := ⟨c3747M,
  GhostNGram.check_neverHalts c3747M c3747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3747t_closed)⟩
noncomputable def c3748M : Machine 4 := unpackMachine4 12287019217
noncomputable def c3748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80fd0cc80c100c0c303cc03c1
noncomputable def c3748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fffef0fbf3ef3f8033
noncomputable def c3748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3748tl c3748tr
noncomputable def c3748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3748t⟩
theorem c3748tl_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tl.values = true := by
  decide +kernel
theorem c3748tr_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748tr.values = true := by
  decide +kernel
theorem c3748t_closed : every (GhostNGram.checkLocal c3748M c3748S 1) c3748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3748tl c3748tr (by decide +kernel) c3748tl_closed c3748tr_closed
noncomputable def c3748 : VerifiedNonhalting4 := ⟨c3748M,
  GhostNGram.check_neverHalts c3748M c3748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3748t_closed)⟩
noncomputable def c3749M : Machine 4 := unpackMachine4 12287027217
noncomputable def c3749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20ff433233c8ff00304f3000c0c3033c00fd
noncomputable def c3749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3330c3cccf3ffbffefcf8cfef3f8033
noncomputable def c3749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3749tl c3749tr
noncomputable def c3749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3749t⟩
theorem c3749tl_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tl.values = true := by
  decide +kernel
theorem c3749tr_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749tr.values = true := by
  decide +kernel
theorem c3749t_closed : every (GhostNGram.checkLocal c3749M c3749S 1) c3749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3749tl c3749tr (by decide +kernel) c3749tl_closed c3749tr_closed
noncomputable def c3749 : VerifiedNonhalting4 := ⟨c3749M,
  GhostNGram.check_neverHalts c3749M c3749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3749t_closed)⟩
noncomputable def c3750M : Machine 4 := unpackMachine4 12350891217
noncomputable def c3750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d0cc8fc10304cc130373f0300733000c3030c3c0f01
noncomputable def c3750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f30c3ff3ef3fbc3e3fc803e0cfbffe
noncomputable def c3750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3750tl c3750tr
noncomputable def c3750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3750t⟩
theorem c3750tl_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tl.values = true := by
  decide +kernel
theorem c3750tr_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750tr.values = true := by
  decide +kernel
theorem c3750t_closed : every (GhostNGram.checkLocal c3750M c3750S 1) c3750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3750tl c3750tr (by decide +kernel) c3750tl_closed c3750tr_closed
noncomputable def c3750 : VerifiedNonhalting4 := ⟨c3750M,
  GhostNGram.check_neverHalts c3750M c3750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3750t_closed)⟩
noncomputable def c3751M : Machine 4 := unpackMachine4 12606883217
noncomputable def c3751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccffffbf3ef3f80333fc833233c80c100c00f00f07c3e
noncomputable def c3751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3751t⟩
theorem c3751t_closed : every (GhostNGram.checkLocal c3751M c3751S 1) c3751t.values = true := by
  decide +kernel
noncomputable def c3751 : VerifiedNonhalting4 := ⟨c3751M,
  GhostNGram.check_neverHalts c3751M c3751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3751t_closed)⟩
noncomputable def c3752M : Machine 4 := unpackMachine4 12670883217
noncomputable def c3752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80330c3ccf200c00c10ccbc3e
noncomputable def c3752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3752t⟩
theorem c3752t_closed : every (GhostNGram.checkLocal c3752M c3752S 1) c3752t.values = true := by
  decide +kernel
noncomputable def c3752 : VerifiedNonhalting4 := ⟨c3752M,
  GhostNGram.check_neverHalts c3752M c3752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3752t_closed)⟩
noncomputable def c3753M : Machine 4 := unpackMachine4 14526883237
noncomputable def c3753tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0333c3ccf030fc0c0f0000c3c03000cc3c0f0
noncomputable def c3753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c304ff0c00304f30cf3fc0f00c0cc303f0c
noncomputable def c3753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c3753tll c3753tlr
noncomputable def c3753trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ffc10cf04f3c10ff040332
noncomputable def c3753trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc30ff033fcff3e3ccf80f3e0fcf80cc3
noncomputable def c3753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3753trl c3753trr
noncomputable def c3753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c3753tl c3753tr
noncomputable def c3753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3753t⟩
theorem c3753tll_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tll.values = true := by
  decide +kernel
theorem c3753tlr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tlr.values = true := by
  decide +kernel
theorem c3753tl_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c3753tll c3753tlr (by decide +kernel) c3753tll_closed c3753tlr_closed
theorem c3753trl_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753trl.values = true := by
  decide +kernel
theorem c3753trr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753trr.values = true := by
  decide +kernel
theorem c3753tr_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3753trl c3753trr (by decide +kernel) c3753trl_closed c3753trr_closed
theorem c3753t_closed : every (GhostNGram.checkLocal c3753M c3753S 2) c3753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c3753tl c3753tr (by decide +kernel) c3753tl_closed c3753tr_closed
noncomputable def c3753 : VerifiedNonhalting4 := ⟨c3753M,
  GhostNGram.check_neverHalts c3753M c3753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3753t_closed)⟩
noncomputable def c3754M : Machine 4 := unpackMachine4 14590883237
noncomputable def c3754tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e8f7bdec0f3a3def7b004e837bdec0f3a0def7b08ce837bdec013a006f7b03ce801bdec00798000a2c00000000600f3a000018004e8000dec233a006f7b0
noncomputable def c3754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x798003651002601bd944079bdeca6c0000000c8040003368201002637b29b00798deca6c3c6637b2970f19bdeca5c002601b29b0009bdeca6c
noncomputable def c3754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420815886256) c3754tll c3754tlr
noncomputable def c3754trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2f66f288003806cdce01e200016380038003892000ecda2248f19bdef65100000190e08009bdef65101e637bd944f198def65101e6f7bd9440006d04382
noncomputable def c3754trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bd9b9c701e2f65e79c0000d9b99f0000f66e67c003800b9c73c7237b2fb8f1cbdecbee0000f7b3738003bdecdce01e2f7b37380003d9b403
noncomputable def c3754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14601678) c3754trl c3754trr
noncomputable def c3754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2564748881) c3754tl c3754tr
noncomputable def c3754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ecdbdef1bde01bdef60dec00d8cda00018000), (unpackWindows 6 3 5 0xf1980f3002603c40038000), c3754t⟩
theorem c3754tll_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tll.values = true := by
  decide +kernel
theorem c3754tlr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tlr.values = true := by
  decide +kernel
theorem c3754tl_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420815886256) c3754tll c3754tlr (by decide +kernel) c3754tll_closed c3754tlr_closed
theorem c3754trl_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754trl.values = true := by
  decide +kernel
theorem c3754trr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754trr.values = true := by
  decide +kernel
theorem c3754tr_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14601678) c3754trl c3754trr (by decide +kernel) c3754trl_closed c3754trr_closed
theorem c3754t_closed : every (GhostNGram.checkLocal c3754M c3754S 2) c3754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2564748881) c3754tl c3754tr (by decide +kernel) c3754tl_closed c3754tr_closed
noncomputable def c3754 : VerifiedNonhalting4 := ⟨c3754M,
  GhostNGram.check_neverHalts c3754M c3754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3754t_closed)⟩
noncomputable def c3755M : Machine 4 := unpackMachine4 14718883237
noncomputable def c3755tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc3c0f0333c3ccf0f0cc3cf30000c3c030f30c0c0f0
noncomputable def c3755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3043f0c3fc3000c13f030330c33fc3cff03c030f30c
noncomputable def c3755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c3755tll c3755tlr
noncomputable def c3755trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf83cf23c0f8fc3e3ff0403320cf04f3c10ff0430f2
noncomputable def c3755trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc0cc30c3fc0cff0000c0c0303cf83f3e3fcf80303
noncomputable def c3755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c3755trl c3755trr
noncomputable def c3755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c3755tl c3755tr
noncomputable def c3755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3755t⟩
theorem c3755tll_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tll.values = true := by
  decide +kernel
theorem c3755tlr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tlr.values = true := by
  decide +kernel
theorem c3755tl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c3755tll c3755tlr (by decide +kernel) c3755tll_closed c3755tlr_closed
theorem c3755trl_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755trl.values = true := by
  decide +kernel
theorem c3755trr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755trr.values = true := by
  decide +kernel
theorem c3755tr_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c3755trl c3755trr (by decide +kernel) c3755trl_closed c3755trr_closed
theorem c3755t_closed : every (GhostNGram.checkLocal c3755M c3755S 2) c3755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c3755tl c3755tr (by decide +kernel) c3755tl_closed c3755tr_closed
noncomputable def c3755 : VerifiedNonhalting4 := ⟨c3755M,
  GhostNGram.check_neverHalts c3755M c3755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3755t_closed)⟩
noncomputable def c3756M : Machine 4 := unpackMachine4 15166883237
noncomputable def c3756tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x65a4590000d568d0779164000355a340001d900000068d1969164000001a340001d954e84968d000000153a12430045968a000000283001d9680000003000000000000000c01968a2800000030069165a0000000c0001d968354e85c24
noncomputable def c3756tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1a4596800000ca5479165a0000032951969178354e85c4c1de45e0d53a17131179178354e85c4c1de71a0000d554e1179c6800035553800065a00000354e196996800000d53865a71a0000d554e0000778354e85c4c
noncomputable def c3756tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1259062034963978804) c3756tlll c3756tllr
noncomputable def c3756tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1de7000d539a8469179c00354e6a10765a64000339a844596990000ce6a10765a7000d539a8469179154e8537991e45e4553a14de641d969154e8537991165a4553a14de6400779154e8537990000064000339a84
noncomputable def c3756tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1de7000d554e6969179c00355539a4765a64000354e694596990000d539a4765a7000d554e690001d900000339a596916400000ce690000000000031004000000e8490c40145968a00000338a4000064000354e69
noncomputable def c3756tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2181403581940472452) c3756tlrl c3756tlrr
noncomputable def c3756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2015314108004) c3756tll c3756tlr
noncomputable def c3756trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1165a4400000d73a1d96910035555ce800001ce8490d71269165a0000ce44a9e4596800033912a65a457000000343800075d53a124d0e0000000000c41c080000021243107020001d7000000343800001c00000d712
noncomputable def c3756trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1d96800d53a16669165a00354e8598765a4400033a1664596910000ce859800000000d53a1661de4570000d5355917915c000354d566917910035555ce9e45e4400d55573a65a4570000d5355800001c00033a166
noncomputable def c3756trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8413738077345594) c3756trll c3756trlr
noncomputable def c3756trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1e4596800ce8594700000700000d657c00000000ce8591f00765a0033a1651da4596800ce859471de45e0d554e45c917917835553917200765a0d554e45c800077835553917265a45e0d554e45c8000000354e84903
noncomputable def c3756trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x779164354e8536b45e4590d53a14dade45e4400d53595f0001d90d53a14dad969164354e8536b45969100354d657c01de4400d53595f45969100000d657c00001ce8493595f1d969100354d657da45e4400d53595f
noncomputable def c3756trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 533012725698353503) c3756trrl c3756trrr
noncomputable def c3756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2181315071254438246) c3756trl c3756trr
noncomputable def c3756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2181403581940584041) c3756tl c3756tr
noncomputable def c3756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0xd53a10035550000d500354e0000ce54e8493a1243000003000000), (unpackWindows 26 4 6 0x45e45e1de45e65a45e0001de79179c69179c00779c1d969c79165a69165a00765a4596991d969945e4591de45965a4590001d90000197917916917910077914596911d969145968a000007000000), c3756t⟩
theorem c3756tlll_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tlll.values = true := by
  decide +kernel
theorem c3756tllr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tllr.values = true := by
  decide +kernel
theorem c3756tll_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1259062034963978804) c3756tlll c3756tllr (by decide +kernel) c3756tlll_closed c3756tllr_closed
theorem c3756tlrl_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tlrl.values = true := by
  decide +kernel
theorem c3756tlrr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tlrr.values = true := by
  decide +kernel
theorem c3756tlr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2181403581940472452) c3756tlrl c3756tlrr (by decide +kernel) c3756tlrl_closed c3756tlrr_closed
theorem c3756tl_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2015314108004) c3756tll c3756tlr (by decide +kernel) c3756tll_closed c3756tlr_closed
theorem c3756trll_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trll.values = true := by
  decide +kernel
theorem c3756trlr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trlr.values = true := by
  decide +kernel
theorem c3756trl_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8413738077345594) c3756trll c3756trlr (by decide +kernel) c3756trll_closed c3756trlr_closed
theorem c3756trrl_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trrl.values = true := by
  decide +kernel
theorem c3756trrr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trrr.values = true := by
  decide +kernel
theorem c3756trr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 533012725698353503) c3756trrl c3756trrr (by decide +kernel) c3756trrl_closed c3756trrr_closed
theorem c3756tr_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2181315071254438246) c3756trl c3756trr (by decide +kernel) c3756trl_closed c3756trr_closed
theorem c3756t_closed : every (GhostNGram.checkLocal c3756M c3756S 3) c3756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2181403581940584041) c3756tl c3756tr (by decide +kernel) c3756tl_closed c3756tr_closed
noncomputable def c3756 : VerifiedNonhalting4 := ⟨c3756M,
  GhostNGram.check_neverHalts c3756M c3756S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3756t_closed)⟩
noncomputable def c3757M : Machine 4 := unpackMachine4 14142883257
noncomputable def c3757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33233cbc3e0304c3200c3c0cc007c32
noncomputable def c3757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3757t⟩
theorem c3757t_closed : every (GhostNGram.checkLocal c3757M c3757S 1) c3757t.values = true := by
  decide +kernel
noncomputable def c3757 : VerifiedNonhalting4 := ⟨c3757M,
  GhostNGram.check_neverHalts c3757M c3757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3757t_closed)⟩
noncomputable def c3758M : Machine 4 := unpackMachine4 14142883277
noncomputable def c3758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fccf23ccbf32f3c833230cbc32c304030f0300c1c0cb332
noncomputable def c3758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3758t⟩
theorem c3758t_closed : every (GhostNGram.checkLocal c3758M c3758S 1) c3758t.values = true := by
  decide +kernel
noncomputable def c3758 : VerifiedNonhalting4 := ⟨c3758M,
  GhostNGram.check_neverHalts c3758M c3758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3758t_closed)⟩
noncomputable def c3759M : Machine 4 := unpackMachine4 14206883297
noncomputable def c3759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f8cf2f3cb0033cc8332ccc80c100c3c0cc307f32
noncomputable def c3759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3759t⟩
theorem c3759t_closed : every (GhostNGram.checkLocal c3759M c3759S 1) c3759t.values = true := by
  decide +kernel
noncomputable def c3759 : VerifiedNonhalting4 := ⟨c3759M,
  GhostNGram.check_neverHalts c3759M c3759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3759t_closed)⟩
noncomputable def c3760M : Machine 4 := unpackMachine4 14270883297
noncomputable def c3760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c80c100c3c0c00070c1
noncomputable def c3760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fb00333fccf2ccc8f32fccbcf2
noncomputable def c3760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3760tl c3760tr
noncomputable def c3760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3760t⟩
theorem c3760tl_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tl.values = true := by
  decide +kernel
theorem c3760tr_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760tr.values = true := by
  decide +kernel
theorem c3760t_closed : every (GhostNGram.checkLocal c3760M c3760S 1) c3760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3760tl c3760tr (by decide +kernel) c3760tl_closed c3760tr_closed
noncomputable def c3760 : VerifiedNonhalting4 := ⟨c3760M,
  GhostNGram.check_neverHalts c3760M c3760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3760t_closed)⟩
noncomputable def c3761M : Machine 4 := unpackMachine4 14334883297
noncomputable def c3761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cb0c100c3c0c0304032
noncomputable def c3761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff00333ffcf23ccbf3233cbc3e
noncomputable def c3761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3761tl c3761tr
noncomputable def c3761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3761t⟩
theorem c3761tl_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tl.values = true := by
  decide +kernel
theorem c3761tr_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761tr.values = true := by
  decide +kernel
theorem c3761t_closed : every (GhostNGram.checkLocal c3761M c3761S 1) c3761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3761tl c3761tr (by decide +kernel) c3761tl_closed c3761tr_closed
noncomputable def c3761 : VerifiedNonhalting4 := ⟨c3761M,
  GhostNGram.check_neverHalts c3761M c3761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3761t_closed)⟩
noncomputable def c3762M : Machine 4 := unpackMachine4 14398883297
noncomputable def c3762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc00ccfff0f8cf2f3c80033cc8332ccc80c100c3c0cc307f32
noncomputable def c3762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3762t⟩
theorem c3762t_closed : every (GhostNGram.checkLocal c3762M c3762S 1) c3762t.values = true := by
  decide +kernel
noncomputable def c3762 : VerifiedNonhalting4 := ⟨c3762M,
  GhostNGram.check_neverHalts c3762M c3762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3762t_closed)⟩
noncomputable def c3763M : Machine 4 := unpackMachine4 14590883297
noncomputable def c3763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc320304f01fc04032f007f0c3007c0c00c0c0c3c30301
noncomputable def c3763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc30f303030c0fffcf8c3ef0fbcf2fcc8cf200fb003
noncomputable def c3763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3763tl c3763tr
noncomputable def c3763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3763t⟩
theorem c3763tl_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tl.values = true := by
  decide +kernel
theorem c3763tr_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763tr.values = true := by
  decide +kernel
theorem c3763t_closed : every (GhostNGram.checkLocal c3763M c3763S 1) c3763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3763tl c3763tr (by decide +kernel) c3763tl_closed c3763tr_closed
noncomputable def c3763 : VerifiedNonhalting4 := ⟨c3763M,
  GhostNGram.check_neverHalts c3763M c3763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3763t_closed)⟩
noncomputable def c3764M : Machine 4 := unpackMachine4 14654883297
noncomputable def c3764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f0fb00330cbc3200c3c0c0304332
noncomputable def c3764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3764t⟩
theorem c3764t_closed : every (GhostNGram.checkLocal c3764M c3764S 1) c3764t.values = true := by
  decide +kernel
noncomputable def c3764 : VerifiedNonhalting4 := ⟨c3764M,
  GhostNGram.check_neverHalts c3764M c3764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3764t_closed)⟩
noncomputable def c3765M : Machine 4 := unpackMachine4 14974883297
noncomputable def c3765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03333ffcf2fcc8cf2f0fb332f0c8332c304030f0300c130c8f32
noncomputable def c3765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3765t⟩
theorem c3765t_closed : every (GhostNGram.checkLocal c3765M c3765S 1) c3765t.values = true := by
  decide +kernel
noncomputable def c3765 : VerifiedNonhalting4 := ⟨c3765M,
  GhostNGram.check_neverHalts c3765M c3765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3765t_closed)⟩
noncomputable def c3766M : Machine 4 := unpackMachine4 15038883297
noncomputable def c3766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ff033f3cbc3e30cff32ccc8f32c304030f0300c10cc8cf2
noncomputable def c3766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3766t⟩
theorem c3766t_closed : every (GhostNGram.checkLocal c3766M c3766S 1) c3766t.values = true := by
  decide +kernel
noncomputable def c3766 : VerifiedNonhalting4 := ⟨c3766M,
  GhostNGram.check_neverHalts c3766M c3766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3766t_closed)⟩
noncomputable def c3767M : Machine 4 := unpackMachine4 15294883297
noncomputable def c3767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ec0cccff0cc8cf200c3c0c0307cf2
noncomputable def c3767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3767t⟩
theorem c3767t_closed : every (GhostNGram.checkLocal c3767M c3767S 1) c3767t.values = true := by
  decide +kernel
noncomputable def c3767 : VerifiedNonhalting4 := ⟨c3767M,
  GhostNGram.check_neverHalts c3767M c3767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3767t_closed)⟩
noncomputable def c3768M : Machine 4 := unpackMachine4 14142883337
noncomputable def c3768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0fbc0c00c000c30300c1
noncomputable def c3768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3768t⟩
theorem c3768t_closed : every (GhostNGram.checkLocal c3768M c3768S 1) c3768t.values = true := by
  decide +kernel
noncomputable def c3768 : VerifiedNonhalting4 := ⟨c3768M,
  GhostNGram.check_neverHalts c3768M c3768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3768t_closed)⟩
noncomputable def c3769M : Machine 4 := unpackMachine4 14142931357
noncomputable def c3769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c10037c0c00c000c3030001
noncomputable def c3769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fc33200c8c32f0c8cf2
noncomputable def c3769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3769tl c3769tr
noncomputable def c3769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3769t⟩
theorem c3769tl_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tl.values = true := by
  decide +kernel
theorem c3769tr_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769tr.values = true := by
  decide +kernel
theorem c3769t_closed : every (GhostNGram.checkLocal c3769M c3769S 1) c3769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3769tl c3769tr (by decide +kernel) c3769tl_closed c3769tr_closed
noncomputable def c3769 : VerifiedNonhalting4 := ⟨c3769M,
  GhostNGram.check_neverHalts c3769M c3769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3769t_closed)⟩
noncomputable def c3770M : Machine 4 := unpackMachine4 14142939357
noncomputable def c3770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cff0cc8c32f0c8cf2f03400d303400100c3c0c0304032
noncomputable def c3770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3770t⟩
theorem c3770t_closed : every (GhostNGram.checkLocal c3770M c3770S 1) c3770t.values = true := by
  decide +kernel
noncomputable def c3770 : VerifiedNonhalting4 := ⟨c3770M,
  GhostNGram.check_neverHalts c3770M c3770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3770t_closed)⟩
noncomputable def c3771M : Machine 4 := unpackMachine4 14143011357
noncomputable def c3771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30cccf333f0c00c00f0f0300cc
noncomputable def c3771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8f3dfcf7c3d03043c130f433d
noncomputable def c3771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3771tll c3771tlr
noncomputable def c3771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33ffff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3771tl c3771tr
noncomputable def c3771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3771t⟩
theorem c3771tll_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tll.values = true := by
  decide +kernel
theorem c3771tlr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tlr.values = true := by
  decide +kernel
theorem c3771tl_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3771tll c3771tlr (by decide +kernel) c3771tll_closed c3771tlr_closed
theorem c3771tr_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771tr.values = true := by
  decide +kernel
theorem c3771t_closed : every (GhostNGram.checkLocal c3771M c3771S 1) c3771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3771tl c3771tr (by decide +kernel) c3771tl_closed c3771tr_closed
noncomputable def c3771 : VerifiedNonhalting4 := ⟨c3771M,
  GhostNGram.check_neverHalts c3771M c3771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3771t_closed)⟩
noncomputable def c3772M : Machine 4 := unpackMachine4 14143019357
noncomputable def c3772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03043c130f7ccc00c3c0cfc33fcc
noncomputable def c3772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3e0cc8cf23fcbf3e
noncomputable def c3772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3772tl c3772tr
noncomputable def c3772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3772t⟩
theorem c3772tl_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tl.values = true := by
  decide +kernel
theorem c3772tr_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772tr.values = true := by
  decide +kernel
theorem c3772t_closed : every (GhostNGram.checkLocal c3772M c3772S 1) c3772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3772tl c3772tr (by decide +kernel) c3772tl_closed c3772tr_closed
noncomputable def c3772 : VerifiedNonhalting4 := ⟨c3772M,
  GhostNGram.check_neverHalts c3772M c3772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3772t_closed)⟩
noncomputable def c3773M : Machine 4 := unpackMachine4 14526883377
noncomputable def c3773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0c303ffc3e00f8c3efcf8332fc300c1f0300300cc0c0c3c30cf2
noncomputable def c3773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3773t⟩
theorem c3773t_closed : every (GhostNGram.checkLocal c3773M c3773S 1) c3773t.values = true := by
  decide +kernel
noncomputable def c3773 : VerifiedNonhalting4 := ⟨c3773M,
  GhostNGram.check_neverHalts c3773M c3773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3773t_closed)⟩
noncomputable def c3774M : Machine 4 := unpackMachine4 14590883377
noncomputable def c3774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80c100c8c323c33f0c00c0c0cf030301
noncomputable def c3774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff3e030c0ff00f8c3efcc8cf2f3cbc3e
noncomputable def c3774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3774tl c3774tr
noncomputable def c3774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3774t⟩
theorem c3774tl_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tl.values = true := by
  decide +kernel
theorem c3774tr_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774tr.values = true := by
  decide +kernel
theorem c3774t_closed : every (GhostNGram.checkLocal c3774M c3774S 1) c3774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3774tl c3774tr (by decide +kernel) c3774tl_closed c3774tr_closed
noncomputable def c3774 : VerifiedNonhalting4 := ⟨c3774M,
  GhostNGram.check_neverHalts c3774M c3774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3774t_closed)⟩
noncomputable def c3775M : Machine 4 := unpackMachine4 14718883377
noncomputable def c3775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c10cc8f0c00c0c0cf033f0c
noncomputable def c3775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0c303fc00330fbc3efcf8303
noncomputable def c3775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3775tl c3775tr
noncomputable def c3775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3775t⟩
theorem c3775tl_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tl.values = true := by
  decide +kernel
theorem c3775tr_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775tr.values = true := by
  decide +kernel
theorem c3775t_closed : every (GhostNGram.checkLocal c3775M c3775S 1) c3775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3775tl c3775tr (by decide +kernel) c3775tl_closed c3775tr_closed
noncomputable def c3775 : VerifiedNonhalting4 := ⟨c3775M,
  GhostNGram.check_neverHalts c3775M c3775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3775t_closed)⟩
noncomputable def c3776M : Machine 4 := unpackMachine4 15166883377
noncomputable def c3776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf2ff300c10f04f0cfc30c0c00c03f0f033ccc
noncomputable def c3776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc0ff3cfbf3e00f8c3ef0fbcfe
noncomputable def c3776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3776tl c3776tr
noncomputable def c3776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3776t⟩
theorem c3776tl_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776tl.values = true := by
  decide +kernel
theorem c3776tr_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776tr.values = true := by
  decide +kernel
theorem c3776t_closed : every (GhostNGram.checkLocal c3776M c3776S 1) c3776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3776tl c3776tr (by decide +kernel) c3776tl_closed c3776tr_closed
noncomputable def c3776 : VerifiedNonhalting4 := ⟨c3776M,
  GhostNGram.check_neverHalts c3776M c3776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3776t_closed)⟩
noncomputable def c3777M : Machine 4 := unpackMachine4 15230883377
noncomputable def c3777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbfcc03043c13c33f0c00c0c0cf033ccc
noncomputable def c3777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc0ff3cfbf3e00f8c3ef0fbcfe
noncomputable def c3777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3777tl c3777tr
noncomputable def c3777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3777t⟩
theorem c3777tl_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tl.values = true := by
  decide +kernel
theorem c3777tr_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777tr.values = true := by
  decide +kernel
theorem c3777t_closed : every (GhostNGram.checkLocal c3777M c3777S 1) c3777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3777tl c3777tr (by decide +kernel) c3777tl_closed c3777tr_closed
noncomputable def c3777 : VerifiedNonhalting4 := ⟨c3777M,
  GhostNGram.check_neverHalts c3777M c3777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3777t_closed)⟩
noncomputable def c3778M : Machine 4 := unpackMachine4 14142939397
noncomputable def c3778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc34ccd0c34c0df034f0d0307f0c0007f3000c3c30f03000d
noncomputable def c3778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3efcfbc3f33c8f32fccbc3200c8c320ccbcf2
noncomputable def c3778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3778tl c3778tr
noncomputable def c3778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3778t⟩
theorem c3778tl_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778tl.values = true := by
  decide +kernel
theorem c3778tr_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778tr.values = true := by
  decide +kernel
theorem c3778t_closed : every (GhostNGram.checkLocal c3778M c3778S 1) c3778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3778tl c3778tr (by decide +kernel) c3778tl_closed c3778tr_closed
noncomputable def c3778 : VerifiedNonhalting4 := ⟨c3778M,
  GhostNGram.check_neverHalts c3778M c3778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3778t_closed)⟩
noncomputable def c3779M : Machine 4 := unpackMachine4 14142979397
noncomputable def c3779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40c130f7c3d3033c0c00c0c30f0c3c01
noncomputable def c3779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccfff0f803f0cc8cf230f8c3f
noncomputable def c3779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3779tl c3779tr
noncomputable def c3779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3779t⟩
theorem c3779tl_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tl.values = true := by
  decide +kernel
theorem c3779tr_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779tr.values = true := by
  decide +kernel
theorem c3779t_closed : every (GhostNGram.checkLocal c3779M c3779S 1) c3779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3779tl c3779tr (by decide +kernel) c3779tl_closed c3779tr_closed
noncomputable def c3779 : VerifiedNonhalting4 := ⟨c3779M,
  GhostNGram.check_neverHalts c3779M c3779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3779t_closed)⟩
noncomputable def c3780M : Machine 4 := unpackMachine4 14143019397
noncomputable def c3780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff7fcc03043c1ffc3c0c00c3c30f3c3ccc
noncomputable def c3780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccfff0fbcfe0cc8cf23fcbffe
noncomputable def c3780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3780tl c3780tr
noncomputable def c3780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3780t⟩
theorem c3780tl_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tl.values = true := by
  decide +kernel
theorem c3780tr_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780tr.values = true := by
  decide +kernel
theorem c3780t_closed : every (GhostNGram.checkLocal c3780M c3780S 1) c3780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3780tl c3780tr (by decide +kernel) c3780tl_closed c3780tr_closed
noncomputable def c3780 : VerifiedNonhalting4 := ⟨c3780M,
  GhostNGram.check_neverHalts c3780M c3780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3780t_closed)⟩
noncomputable def c3781M : Machine 4 := unpackMachine4 14142931437
noncomputable def c3781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc1f3f3ffc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cff3fc833233c8fcdf3343cdff37c3e
noncomputable def c3781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3781tl c3781tr
noncomputable def c3781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3781t⟩
theorem c3781tl_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tl.values = true := by
  decide +kernel
theorem c3781tr_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781tr.values = true := by
  decide +kernel
theorem c3781t_closed : every (GhostNGram.checkLocal c3781M c3781S 1) c3781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3781tl c3781tr (by decide +kernel) c3781tl_closed c3781tr_closed
noncomputable def c3781 : VerifiedNonhalting4 := ⟨c3781M,
  GhostNGram.check_neverHalts c3781M c3781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3781t_closed)⟩
noncomputable def c3782M : Machine 4 := unpackMachine4 14142939437
noncomputable def c3782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c3782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3337c0d030400d303430d
noncomputable def c3782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c3782tll c3782tlr
noncomputable def c3782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc32ff3403230c8332
noncomputable def c3782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c3782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3782trl c3782trr
noncomputable def c3782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3782tl c3782tr
noncomputable def c3782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3782t⟩
theorem c3782tll_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tll.values = true := by
  decide +kernel
theorem c3782tlr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tlr.values = true := by
  decide +kernel
theorem c3782tl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c3782tll c3782tlr (by decide +kernel) c3782tll_closed c3782tlr_closed
theorem c3782trl_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782trl.values = true := by
  decide +kernel
theorem c3782trr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782trr.values = true := by
  decide +kernel
theorem c3782tr_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3782trl c3782trr (by decide +kernel) c3782trl_closed c3782trr_closed
theorem c3782t_closed : every (GhostNGram.checkLocal c3782M c3782S 1) c3782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3782tl c3782tr (by decide +kernel) c3782tl_closed c3782tr_closed
noncomputable def c3782 : VerifiedNonhalting4 := ⟨c3782M,
  GhostNGram.check_neverHalts c3782M c3782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3782t_closed)⟩
noncomputable def c3783M : Machine 4 := unpackMachine4 14142979437
noncomputable def c3783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3e0cc8cf2f0f8cfd0307c3df0f0030f0c0c3cf007cfd
noncomputable def c3783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3783t⟩
theorem c3783t_closed : every (GhostNGram.checkLocal c3783M c3783S 1) c3783t.values = true := by
  decide +kernel
noncomputable def c3783 : VerifiedNonhalting4 := ⟨c3783M,
  GhostNGram.check_neverHalts c3783M c3783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3783t_closed)⟩
noncomputable def c3784M : Machine 4 := unpackMachine4 14143011437
noncomputable def c3784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3784t⟩
theorem c3784t_closed : every (GhostNGram.checkLocal c3784M c3784S 1) c3784t.values = true := by
  decide +kernel
noncomputable def c3784 : VerifiedNonhalting4 := ⟨c3784M,
  GhostNGram.check_neverHalts c3784M c3784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3784t_closed)⟩
noncomputable def c3785M : Machine 4 := unpackMachine4 14143019437
noncomputable def c3785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c3785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fbcfe0cc8cf23fcbffe
noncomputable def c3785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3785tl c3785tr
noncomputable def c3785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3785t⟩
theorem c3785tl_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tl.values = true := by
  decide +kernel
theorem c3785tr_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785tr.values = true := by
  decide +kernel
theorem c3785t_closed : every (GhostNGram.checkLocal c3785M c3785S 1) c3785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3785tl c3785tr (by decide +kernel) c3785tl_closed c3785tr_closed
noncomputable def c3785 : VerifiedNonhalting4 := ⟨c3785M,
  GhostNGram.check_neverHalts c3785M c3785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3785t_closed)⟩
noncomputable def c3786M : Machine 4 := unpackMachine4 14143027437
noncomputable def c3786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c3f433fc3cff3f3fcfc0f0f0fc000c3f0303c0f3f0fc
noncomputable def c3786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc30ff03ffc3fff0cff8f3fe00cc830f23c0fbf3fe
noncomputable def c3786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3786tl c3786tr
noncomputable def c3786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3786t⟩
theorem c3786tl_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tl.values = true := by
  decide +kernel
theorem c3786tr_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786tr.values = true := by
  decide +kernel
theorem c3786t_closed : every (GhostNGram.checkLocal c3786M c3786S 2) c3786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3786tl c3786tr (by decide +kernel) c3786tl_closed c3786tr_closed
noncomputable def c3786 : VerifiedNonhalting4 := ⟨c3786M,
  GhostNGram.check_neverHalts c3786M c3786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3786t_closed)⟩
noncomputable def c3787M : Machine 4 := unpackMachine4 14143035437
noncomputable def c3787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33cbc3ef3ffcfd0304cfd33f0030f0c3c3cf3f0332
noncomputable def c3787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3787t⟩
theorem c3787t_closed : every (GhostNGram.checkLocal c3787M c3787S 1) c3787t.values = true := by
  decide +kernel
noncomputable def c3787 : VerifiedNonhalting4 := ⟨c3787M,
  GhostNGram.check_neverHalts c3787M c3787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3787t_closed)⟩
noncomputable def c3788M : Machine 4 := unpackMachine4 14142883457
noncomputable def c3788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03fc0c10ccbc3c00c0c3cf004cf2
noncomputable def c3788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3788t⟩
theorem c3788t_closed : every (GhostNGram.checkLocal c3788M c3788S 1) c3788t.values = true := by
  decide +kernel
noncomputable def c3788 : VerifiedNonhalting4 := ⟨c3788M,
  GhostNGram.check_neverHalts c3788M c3788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3788t_closed)⟩
noncomputable def c3789M : Machine 4 := unpackMachine4 14206883497
noncomputable def c3789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf0f33c30cf3c33c0ccf3c03c3c0f3c030000c0c030300f0033c
noncomputable def c3789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ef0cf830f23c0f8033e3c307f0c10030430c1cc3040332
noncomputable def c3789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c3789tll c3789tlr
noncomputable def c3789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30f30c33c30ff0c3cc00ff003cccf8f33efccf830c3
noncomputable def c3789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3ffccff0f3ff3cffcc3fc0cff3f30ffcc30c3fcccff
noncomputable def c3789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c3789trl c3789trr
noncomputable def c3789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3789tl c3789tr
noncomputable def c3789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3789t⟩
theorem c3789tll_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tll.values = true := by
  decide +kernel
theorem c3789tlr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tlr.values = true := by
  decide +kernel
theorem c3789tl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c3789tll c3789tlr (by decide +kernel) c3789tll_closed c3789tlr_closed
theorem c3789trl_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789trl.values = true := by
  decide +kernel
theorem c3789trr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789trr.values = true := by
  decide +kernel
theorem c3789tr_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c3789trl c3789trr (by decide +kernel) c3789trl_closed c3789trr_closed
theorem c3789t_closed : every (GhostNGram.checkLocal c3789M c3789S 2) c3789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3789tl c3789tr (by decide +kernel) c3789tl_closed c3789tr_closed
noncomputable def c3789 : VerifiedNonhalting4 := ⟨c3789M,
  GhostNGram.check_neverHalts c3789M c3789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3789t_closed)⟩
noncomputable def c3790M : Machine 4 := unpackMachine4 14270883497
noncomputable def c3790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cbc3ef00cc32f0cb00100c3c3c0304332
noncomputable def c3790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3790t⟩
theorem c3790t_closed : every (GhostNGram.checkLocal c3790M c3790S 1) c3790t.values = true := by
  decide +kernel
noncomputable def c3790 : VerifiedNonhalting4 := ⟨c3790M,
  GhostNGram.check_neverHalts c3790M c3790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3790t_closed)⟩
noncomputable def c3791M : Machine 4 := unpackMachine4 14334883497
noncomputable def c3791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cb0c100c3c3c0307032
noncomputable def c3791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ffcf23ccbf3233cbc3e
noncomputable def c3791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3791tl c3791tr
noncomputable def c3791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3791t⟩
theorem c3791tl_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tl.values = true := by
  decide +kernel
theorem c3791tr_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791tr.values = true := by
  decide +kernel
theorem c3791t_closed : every (GhostNGram.checkLocal c3791M c3791S 1) c3791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3791tl c3791tr (by decide +kernel) c3791tl_closed c3791tr_closed
noncomputable def c3791 : VerifiedNonhalting4 := ⟨c3791M,
  GhostNGram.check_neverHalts c3791M c3791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3791t_closed)⟩
noncomputable def c3792M : Machine 4 := unpackMachine4 14398883497
noncomputable def c3792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc003f3cbc3ec00ff32ccc8f32c304030f0f00c10cc8cf2
noncomputable def c3792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3792t⟩
theorem c3792t_closed : every (GhostNGram.checkLocal c3792M c3792S 1) c3792t.values = true := by
  decide +kernel
noncomputable def c3792 : VerifiedNonhalting4 := ⟨c3792M,
  GhostNGram.check_neverHalts c3792M c3792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3792t_closed)⟩
noncomputable def c3793M : Machine 4 := unpackMachine4 14526883497
noncomputable def c3793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef00ccff030433200c0c3cf0f0cf2
noncomputable def c3793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3793t⟩
theorem c3793t_closed : every (GhostNGram.checkLocal c3793M c3793S 1) c3793t.values = true := by
  decide +kernel
noncomputable def c3793 : VerifiedNonhalting4 := ⟨c3793M,
  GhostNGram.check_neverHalts c3793M c3793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3793t_closed)⟩
noncomputable def c3794M : Machine 4 := unpackMachine4 14654883497
noncomputable def c3794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc0303fc33233cbc3c00c0c3c0304c3e
noncomputable def c3794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3794t⟩
theorem c3794t_closed : every (GhostNGram.checkLocal c3794M c3794S 1) c3794t.values = true := by
  decide +kernel
noncomputable def c3794 : VerifiedNonhalting4 := ⟨c3794M,
  GhostNGram.check_neverHalts c3794M c3794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3794t_closed)⟩
noncomputable def c3795M : Machine 4 := unpackMachine4 14910883497
noncomputable def c3795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3330fbc3e03fc0c10ccbc3c00c0c3cf004cf2
noncomputable def c3795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3795t⟩
theorem c3795t_closed : every (GhostNGram.checkLocal c3795M c3795S 1) c3795t.values = true := by
  decide +kernel
noncomputable def c3795 : VerifiedNonhalting4 := ⟨c3795M,
  GhostNGram.check_neverHalts c3795M c3795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3795t_closed)⟩
noncomputable def c3796M : Machine 4 := unpackMachine4 14974883497
noncomputable def c3796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef0cccfff0c833200c3c3c0304cf2
noncomputable def c3796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3796t⟩
theorem c3796t_closed : every (GhostNGram.checkLocal c3796M c3796S 1) c3796t.values = true := by
  decide +kernel
noncomputable def c3796 : VerifiedNonhalting4 := ⟨c3796M,
  GhostNGram.check_neverHalts c3796M c3796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3796t_closed)⟩
noncomputable def c3797M : Machine 4 := unpackMachine4 15038883497
noncomputable def c3797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fc33200c3c3c0304cf2
noncomputable def c3797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3797t⟩
theorem c3797t_closed : every (GhostNGram.checkLocal c3797M c3797S 1) c3797t.values = true := by
  decide +kernel
noncomputable def c3797 : VerifiedNonhalting4 := ⟨c3797M,
  GhostNGram.check_neverHalts c3797M c3797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3797t_closed)⟩
noncomputable def c3798M : Machine 4 := unpackMachine4 15358883497
noncomputable def c3798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fc33200c3c3c0304cf2
noncomputable def c3798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3798t⟩
theorem c3798t_closed : every (GhostNGram.checkLocal c3798M c3798S 1) c3798t.values = true := by
  decide +kernel
noncomputable def c3798 : VerifiedNonhalting4 := ⟨c3798M,
  GhostNGram.check_neverHalts c3798M c3798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3798t_closed)⟩
noncomputable def c3799M : Machine 4 := unpackMachine4 14142883537
noncomputable def c3799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3799tl c3799tr
noncomputable def c3799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3799t⟩
theorem c3799tl_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tl.values = true := by
  decide +kernel
theorem c3799tr_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799tr.values = true := by
  decide +kernel
theorem c3799t_closed : every (GhostNGram.checkLocal c3799M c3799S 1) c3799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3799tl c3799tr (by decide +kernel) c3799tl_closed c3799tr_closed
noncomputable def c3799 : VerifiedNonhalting4 := ⟨c3799M,
  GhostNGram.check_neverHalts c3799M c3799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3799t_closed)⟩
noncomputable def c3800M : Machine 4 := unpackMachine4 14142931557
noncomputable def c3800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33fc33233cbc3efcf00c100c3c3c0cf0ccd
noncomputable def c3800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3800t⟩
theorem c3800t_closed : every (GhostNGram.checkLocal c3800M c3800S 1) c3800t.values = true := by
  decide +kernel
noncomputable def c3800 : VerifiedNonhalting4 := ⟨c3800M,
  GhostNGram.check_neverHalts c3800M c3800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3800t_closed)⟩
noncomputable def c3801M : Machine 4 := unpackMachine4 14142939557
noncomputable def c3801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc34ccdf03430d3c340c10037f3c00c3c3c0004c0d
noncomputable def c3801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3cbc3efcf8f32fccbc3200c8c320cc8cf2
noncomputable def c3801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3801tl c3801tr
noncomputable def c3801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3801t⟩
theorem c3801tl_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801tl.values = true := by
  decide +kernel
theorem c3801tr_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801tr.values = true := by
  decide +kernel
theorem c3801t_closed : every (GhostNGram.checkLocal c3801M c3801S 1) c3801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3801tl c3801tr (by decide +kernel) c3801tl_closed c3801tr_closed
noncomputable def c3801 : VerifiedNonhalting4 := ⟨c3801M,
  GhostNGram.check_neverHalts c3801M c3801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3801t_closed)⟩
noncomputable def c3802M : Machine 4 := unpackMachine4 14142979557
noncomputable def c3802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c0100c0c3cf0f00c1
noncomputable def c3802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef3f433233cbc3e
noncomputable def c3802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3802tl c3802tr
noncomputable def c3802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3802t⟩
theorem c3802tl_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tl.values = true := by
  decide +kernel
theorem c3802tr_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802tr.values = true := by
  decide +kernel
theorem c3802t_closed : every (GhostNGram.checkLocal c3802M c3802S 1) c3802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3802tl c3802tr (by decide +kernel) c3802tl_closed c3802tr_closed
noncomputable def c3802 : VerifiedNonhalting4 := ⟨c3802M,
  GhostNGram.check_neverHalts c3802M c3802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3802t_closed)⟩
noncomputable def c3803M : Machine 4 := unpackMachine4 14143011557
noncomputable def c3803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f043fc00c3c3cf3f3ffc
noncomputable def c3803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3803tl c3803tr
noncomputable def c3803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3803t⟩
theorem c3803tl_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tl.values = true := by
  decide +kernel
theorem c3803tr_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803tr.values = true := by
  decide +kernel
theorem c3803t_closed : every (GhostNGram.checkLocal c3803M c3803S 1) c3803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3803tl c3803tr (by decide +kernel) c3803tl_closed c3803tr_closed
noncomputable def c3803 : VerifiedNonhalting4 := ⟨c3803M,
  GhostNGram.check_neverHalts c3803M c3803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3803t_closed)⟩
noncomputable def c3804M : Machine 4 := unpackMachine4 14143019557
noncomputable def c3804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43c133f7ffc00c3c3cf3f00c1
noncomputable def c3804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3804tl c3804tr
noncomputable def c3804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3804t⟩
theorem c3804tl_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tl.values = true := by
  decide +kernel
theorem c3804tr_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804tr.values = true := by
  decide +kernel
theorem c3804t_closed : every (GhostNGram.checkLocal c3804M c3804S 1) c3804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3804tl c3804tr (by decide +kernel) c3804tl_closed c3804tr_closed
noncomputable def c3804 : VerifiedNonhalting4 := ⟨c3804M,
  GhostNGram.check_neverHalts c3804M c3804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3804t_closed)⟩
noncomputable def c3805M : Machine 4 := unpackMachine4 14398883577
noncomputable def c3805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fcbffc030433233f3cfc00c0c3cf0f0ffc
noncomputable def c3805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c3805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3805tl c3805tr
noncomputable def c3805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3805t⟩
theorem c3805tl_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805tl.values = true := by
  decide +kernel
theorem c3805tr_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805tr.values = true := by
  decide +kernel
theorem c3805t_closed : every (GhostNGram.checkLocal c3805M c3805S 1) c3805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3805tl c3805tr (by decide +kernel) c3805tl_closed c3805tr_closed
noncomputable def c3805 : VerifiedNonhalting4 := ⟨c3805M,
  GhostNGram.check_neverHalts c3805M c3805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3805t_closed)⟩
noncomputable def c3806M : Machine 4 := unpackMachine4 14526883577
noncomputable def c3806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c8ffcfff00c1fcf0cfc00c0330f0f3cfc
noncomputable def c3806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffffe0f0ccfff3f83fef0fbf3e33f8ffe
noncomputable def c3806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3806tl c3806tr
noncomputable def c3806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3806t⟩
theorem c3806tl_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tl.values = true := by
  decide +kernel
theorem c3806tr_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806tr.values = true := by
  decide +kernel
theorem c3806t_closed : every (GhostNGram.checkLocal c3806M c3806S 1) c3806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3806tl c3806tr (by decide +kernel) c3806tl_closed c3806tr_closed
noncomputable def c3806 : VerifiedNonhalting4 := ⟨c3806M,
  GhostNGram.check_neverHalts c3806M c3806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3806t_closed)⟩
noncomputable def c3807M : Machine 4 := unpackMachine4 14590883577
noncomputable def c3807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fccbc3200c8c320cc83013ff3ffc33f0030f0f3f3cf3f00c1
noncomputable def c3807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcff0ff8cfef3fbc3e3fcbff2fcf8ffe
noncomputable def c3807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3807tl c3807tr
noncomputable def c3807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3807t⟩
theorem c3807tl_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tl.values = true := by
  decide +kernel
theorem c3807tr_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807tr.values = true := by
  decide +kernel
theorem c3807t_closed : every (GhostNGram.checkLocal c3807M c3807S 1) c3807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3807tl c3807tr (by decide +kernel) c3807tl_closed c3807tr_closed
noncomputable def c3807 : VerifiedNonhalting4 := ⟨c3807M,
  GhostNGram.check_neverHalts c3807M c3807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3807t_closed)⟩
noncomputable def c3808M : Machine 4 := unpackMachine4 14718883577
noncomputable def c3808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3e030433233cbcfc3ff3f3c00c3c3c33f3ffc
noncomputable def c3808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3030f0ccff3ffbffe33fbcfe0ff8003
noncomputable def c3808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3808tl c3808tr
noncomputable def c3808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3808t⟩
theorem c3808tl_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tl.values = true := by
  decide +kernel
theorem c3808tr_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808tr.values = true := by
  decide +kernel
theorem c3808t_closed : every (GhostNGram.checkLocal c3808M c3808S 1) c3808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3808tl c3808tr (by decide +kernel) c3808tl_closed c3808tr_closed
noncomputable def c3808 : VerifiedNonhalting4 := ⟨c3808M,
  GhostNGram.check_neverHalts c3808M c3808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3808t_closed)⟩
noncomputable def c3809M : Machine 4 := unpackMachine4 15038883577
noncomputable def c3809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80c10cc8cf2f3f0ffc00c3c3c33f3ffc
noncomputable def c3809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3809tl c3809tr
noncomputable def c3809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3809t⟩
theorem c3809tl_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tl.values = true := by
  decide +kernel
theorem c3809tr_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809tr.values = true := by
  decide +kernel
theorem c3809t_closed : every (GhostNGram.checkLocal c3809M c3809S 1) c3809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3809tl c3809tr (by decide +kernel) c3809tl_closed c3809tr_closed
noncomputable def c3809 : VerifiedNonhalting4 := ⟨c3809M,
  GhostNGram.check_neverHalts c3809M c3809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3809t_closed)⟩
noncomputable def c3810M : Machine 4 := unpackMachine4 15166883577
noncomputable def c3810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbffc03043c133f3cfc00c03f0f0f0ffc
noncomputable def c3810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c3810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3810tl c3810tr
noncomputable def c3810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3810t⟩
theorem c3810tl_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tl.values = true := by
  decide +kernel
theorem c3810tr_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810tr.values = true := by
  decide +kernel
theorem c3810t_closed : every (GhostNGram.checkLocal c3810M c3810S 1) c3810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3810tl c3810tr (by decide +kernel) c3810tl_closed c3810tr_closed
noncomputable def c3810 : VerifiedNonhalting4 := ⟨c3810M,
  GhostNGram.check_neverHalts c3810M c3810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3810t_closed)⟩
noncomputable def c3811M : Machine 4 := unpackMachine4 15230883577
noncomputable def c3811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80c10f04332f3f0ffc00c3c3c33f3ffc
noncomputable def c3811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c3811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3811tl c3811tr
noncomputable def c3811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3811t⟩
theorem c3811tl_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tl.values = true := by
  decide +kernel
theorem c3811tr_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811tr.values = true := by
  decide +kernel
theorem c3811t_closed : every (GhostNGram.checkLocal c3811M c3811S 1) c3811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3811tl c3811tr (by decide +kernel) c3811tl_closed c3811tr_closed
noncomputable def c3811 : VerifiedNonhalting4 := ⟨c3811M,
  GhostNGram.check_neverHalts c3811M c3811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3811t_closed)⟩
noncomputable def c3812M : Machine 4 := unpackMachine4 15614891217
noncomputable def c3812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f0c10cf043fc130fc0cff0000c3c030303c000c1
noncomputable def c3812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0f3e0330c30ff3c0f8033e0fc3403320c3c8333e
noncomputable def c3812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3812tl c3812tr
noncomputable def c3812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3812t⟩
theorem c3812tl_closed : every (GhostNGram.checkLocal c3812M c3812S 2) c3812tl.values = true := by
  decide +kernel
theorem c3812tr_closed : every (GhostNGram.checkLocal c3812M c3812S 2) c3812tr.values = true := by
  decide +kernel
theorem c3812t_closed : every (GhostNGram.checkLocal c3812M c3812S 2) c3812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3812tl c3812tr (by decide +kernel) c3812tl_closed c3812tr_closed
noncomputable def c3812 : VerifiedNonhalting4 := ⟨c3812M,
  GhostNGram.check_neverHalts c3812M c3812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3812t_closed)⟩
noncomputable def c3813M : Machine 4 := unpackMachine4 15678891217
noncomputable def c3813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c034330d3c30433c10ff04cff000304c0f0000c3c03030fc030c1
noncomputable def c3813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff033fc0cc300cfc0f3f00cf8333e00cc830f23c0f80f3e
noncomputable def c3813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3813tl c3813tr
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3813t⟩
theorem c3813tl_closed : every (GhostNGram.checkLocal c3813M c3813S 2) c3813tl.values = true := by
  decide +kernel
theorem c3813tr_closed : every (GhostNGram.checkLocal c3813M c3813S 2) c3813tr.values = true := by
  decide +kernel
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 2) c3813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3813tl c3813tr (by decide +kernel) c3813tl_closed c3813tr_closed
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 15806891217
noncomputable def c3814tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0333c3ccf030fc0c0f0000c3c03000cc3c0f0
noncomputable def c3814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff04f3c10ff040cc1f3fc000c13c30433c1
noncomputable def c3814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c3814tll c3814tlr
noncomputable def c3814trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f830f20f3c8ff0d0cc34f30d0fc340332
noncomputable def c3814trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc30ff033fcff3e3ccf80f3e0fcf80cc3
noncomputable def c3814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3814trl c3814trr
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3814t⟩
theorem c3814tll_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814tll.values = true := by
  decide +kernel
theorem c3814tlr_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814tlr.values = true := by
  decide +kernel
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c3814tll c3814tlr (by decide +kernel) c3814tll_closed c3814tlr_closed
theorem c3814trl_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814trl.values = true := by
  decide +kernel
theorem c3814trr_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814trr.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3814trl c3814trr (by decide +kernel) c3814trl_closed c3814trr_closed
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 2) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 15870891217
noncomputable def c3815tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ce8d6b5b01f3a35ad6c03ce836b5b01f3a0dad6c004e8d6b5b00f3a006d6c07ce801b5b0013a00036c000000000600f3a000018004e801b5b0013a0dad6c0
noncomputable def c3815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef9b5ad8513be636c2974ef98dad8510026d6b6144079b5ad851002601b61440098dad85100010da08040798000a2d01e6000e1440798dad851
noncomputable def c3815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c3815tll c3815tlr
noncomputable def c3815trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ded86f2880038070dce01de00016380038003792000f0da1e48079b5b0a6d00000190e080798db0a6d002601c29b40098db0a6d0026d6c29b40006d04382
noncomputable def c3815trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b61b9bf01ded85e79c0000e1b99f0000d86e67c003800b9bf3bf236c2fb8efcb5b0bee0000d6c3738003b5b0dce01ded6c3738000361b403
noncomputable def c3815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14355918) c3815trl c3815trr
noncomputable def c3815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029103618653) c3815tl c3815tr
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b0db5b01b6001c1ad68dad00db0da00018000), (unpackWindows 6 3 5 0xef980f3002603bc0038000), c3815t⟩
theorem c3815tll_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tll.values = true := by
  decide +kernel
theorem c3815tlr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tlr.values = true := by
  decide +kernel
theorem c3815tl_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c3815tll c3815tlr (by decide +kernel) c3815tll_closed c3815tlr_closed
theorem c3815trl_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815trl.values = true := by
  decide +kernel
theorem c3815trr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815trr.values = true := by
  decide +kernel
theorem c3815tr_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14355918) c3815trl c3815trr (by decide +kernel) c3815trl_closed c3815trr_closed
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 2) c3815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029103618653) c3815tl c3815tr (by decide +kernel) c3815tl_closed c3815tr_closed
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 15934891217
noncomputable def c3816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3ccf030fc3c0f0000c3c030303c0ccf0
noncomputable def c3816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0343fc13ff0433c1f3fc000c13c304f3c1
noncomputable def c3816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c3816tll c3816tlr
noncomputable def c3816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc30ff033fcff3e03cf83f3e0330c333e0f3c8f03e00cc8f30d0fc34ff0d0c3c8f33e
noncomputable def c3816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3816tl c3816tr
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3816t⟩
theorem c3816tll_closed : every (GhostNGram.checkLocal c3816M c3816S 2) c3816tll.values = true := by
  decide +kernel
theorem c3816tlr_closed : every (GhostNGram.checkLocal c3816M c3816S 2) c3816tlr.values = true := by
  decide +kernel
theorem c3816tl_closed : every (GhostNGram.checkLocal c3816M c3816S 2) c3816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c3816tll c3816tlr (by decide +kernel) c3816tll_closed c3816tlr_closed
theorem c3816tr_closed : every (GhostNGram.checkLocal c3816M c3816S 2) c3816tr.values = true := by
  decide +kernel
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 2) c3816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3816tl c3816tr (by decide +kernel) c3816tl_closed c3816tr_closed
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 15998891217
noncomputable def c3817tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc3c0f0333c3ccf0f0cc3cf30000c3c030f30c0c0f0
noncomputable def c3817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f3c10ff04ffc13c304fcc133fc3cff00030433c1
noncomputable def c3817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c3817tll c3817tlr
noncomputable def c3817trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf83cf23c0f8fc3e3fc3403320cc34f30d0fc3430f2
noncomputable def c3817trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc0cc30c3fc0cff0000c0c0303cf83f3e3fcf80303
noncomputable def c3817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c3817trl c3817trr
noncomputable def c3817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c3817tl c3817tr
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3817t⟩
theorem c3817tll_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817tll.values = true := by
  decide +kernel
theorem c3817tlr_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817tlr.values = true := by
  decide +kernel
theorem c3817tl_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c3817tll c3817tlr (by decide +kernel) c3817tll_closed c3817tlr_closed
theorem c3817trl_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817trl.values = true := by
  decide +kernel
theorem c3817trr_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817trr.values = true := by
  decide +kernel
theorem c3817tr_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c3817trl c3817trr (by decide +kernel) c3817trl_closed c3817trr_closed
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 2) c3817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c3817tl c3817tr (by decide +kernel) c3817tl_closed c3817tr_closed
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 16190891217
noncomputable def c3818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f0c10cf043fc130fc0cff0000c3c030303c000c1
noncomputable def c3818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03cf80cf30c3fcf03e0fc3403320c3c8333e
noncomputable def c3818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3818tl c3818tr
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3818t⟩
theorem c3818tl_closed : every (GhostNGram.checkLocal c3818M c3818S 2) c3818tl.values = true := by
  decide +kernel
theorem c3818tr_closed : every (GhostNGram.checkLocal c3818M c3818S 2) c3818tr.values = true := by
  decide +kernel
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 2) c3818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3818tl c3818tr (by decide +kernel) c3818tl_closed c3818tr_closed
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 16254891217
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f0c10cf043fc130fc0cff0000c3c030303c000c1
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc3f3e033cc30ff3c0f8333e0fc3403320c3c80f3e
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 2) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 16318891217
noncomputable def c3820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff04f00d0cf04f3c10ff04cff000304c0f0000c3c03030fc0f0c1
noncomputable def c3820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc0cff033cc333f0fcfc333e03cf830f20fc3403323c0f83f3e
noncomputable def c3820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3820tl c3820tr
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3820t⟩
theorem c3820tl_closed : every (GhostNGram.checkLocal c3820M c3820S 2) c3820tl.values = true := by
  decide +kernel
theorem c3820tr_closed : every (GhostNGram.checkLocal c3820M c3820S 2) c3820tr.values = true := by
  decide +kernel
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 2) c3820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3820tl c3820tr (by decide +kernel) c3820tl_closed c3820tr_closed
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 16638891217
noncomputable def c3821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0f33c0c3f0f0fc3c0f0000c3c030303c0ccf0
noncomputable def c3821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc34ffc13c034f3c100304f0c10cf043fc1
noncomputable def c3821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c3821tll c3821tlr
noncomputable def c3821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8f03e0ccf830f20fc34ff0d00cc83cf2
noncomputable def c3821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc30ff033fc03f30fcf8ff3e033cc0ff3
noncomputable def c3821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c3821trl c3821trr
noncomputable def c3821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c3821tl c3821tr
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3821t⟩
theorem c3821tll_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821tll.values = true := by
  decide +kernel
theorem c3821tlr_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821tlr.values = true := by
  decide +kernel
theorem c3821tl_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c3821tll c3821tlr (by decide +kernel) c3821tll_closed c3821tlr_closed
theorem c3821trl_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821trl.values = true := by
  decide +kernel
theorem c3821trr_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821trr.values = true := by
  decide +kernel
theorem c3821tr_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c3821trl c3821trr (by decide +kernel) c3821trl_closed c3821trr_closed
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 2) c3821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c3821tl c3821tr (by decide +kernel) c3821tl_closed c3821tr_closed
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 15422907217
noncomputable def c3822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fccf23ccbf32f3c833230cbc32f03403003070c1c0cb332
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3822t⟩
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  decide +kernel
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3823M : Machine 4 := unpackMachine4 15486915217
noncomputable def c3823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f8cf2f3cb0033cc8332cccb0c100c00c1f037f32
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3823t⟩
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  decide +kernel
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 16446915217
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37c0d0f373cd03070c100c0cf0f3c0c0d
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03303ff0ff33cbcf2ccc8f32fccbc3e
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 15422931337
noncomputable def c3825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f80c100c000c3033c0d
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  decide +kernel
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 15422931357
noncomputable def c3826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f800d00c0c0c0307c0d
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  decide +kernel
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 15422931437
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf037f0d3cf0c3c0cf00c13fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c8fcdf3343cdff34ff2
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 15422931537
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3343c1f037f0d3cf00fc00c03f030f00c1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3e0cc8cf23fcbf3e
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 15422931557
noncomputable def c3829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8cff0cc8cf2f0fbc0dfc34c3c00c033003040cd
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  decide +kernel
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 15422939217
noncomputable def c3830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cbc320ccbc3e00c8c0df0340c100c00010034c32
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3830t⟩
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  decide +kernel
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 15806947217
noncomputable def c3831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0c303ffc3e00f8c3efcf83323c37f0d30340300cc00c1f034cf2
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  decide +kernel
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 16446947217
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8cf2fc37ccdff34c0df0340c100c03f00f04f0d
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe03cc0ff3cfbf3e00f8c3ef0fbcfe
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 15806955217
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc340c13037c0df004f0100c03303007f01
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03f30fc0fff0fbf3e33c803e30f80c3
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 16446955217
noncomputable def c3834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37f0df337c0dff04c0d3c37cc1fc040c1f0040300fc0c013c043c1
noncomputable def c3834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcc3f03cc03f3cffcfe3cfbf3e30f8cf23fc803ef0fbffe
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3834t⟩
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tl.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tr.values = true := by
  decide +kernel
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 15422971237
noncomputable def c3835tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc333c00cfc030f0ccfc0c0f0f0000c30030f00c3f0f0
noncomputable def c3835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0ccf4f33dfccf4f03df0304f0c1fc307f03d
noncomputable def c3835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3835tll c3835tlr
noncomputable def c3835trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f830f2fc3c8f03e00cc8f3320cff4f3fdfcff7f332
noncomputable def c3835trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff033fc3cff3f3fcf0ff3ccfbf33e0c3fff0ff
noncomputable def c3835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3835trl c3835trr
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c3835t⟩
theorem c3835tll_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tll.values = true := by
  decide +kernel
theorem c3835tlr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tlr.values = true := by
  decide +kernel
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3835tll c3835tlr (by decide +kernel) c3835tll_closed c3835tlr_closed
theorem c3835trl_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835trl.values = true := by
  decide +kernel
theorem c3835trr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835trr.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3835trl c3835trr (by decide +kernel) c3835trl_closed c3835trr_closed
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 2) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 15422971277
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f703203070c100c3c30f033c3d
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cbc3e33fff320ccb3323cc8cf2
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 15422971337
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33cbcfd0ccbc3ef0f7c0c030400c00c3c303030cfd
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 15422971377
noncomputable def c3838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30f833233cbc3e33f4c3df0f7c0c00c3c300307cfd
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3838t⟩
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  decide +kernel
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 15422971397
noncomputable def c3839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c0100c3c30f0300c1
noncomputable def c3839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33c8c3ef0fbc3f
noncomputable def c3839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3839tl c3839tr
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3839t⟩
theorem c3839tl_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tl.values = true := by
  decide +kernel
theorem c3839tr_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839tr.values = true := by
  decide +kernel
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3839tl c3839tr (by decide +kernel) c3839tl_closed c3839tr_closed
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 15422971457
noncomputable def c3840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3e0cc8cf2f0f8cfd30f7c3df004030f0c3c3c0307cfd
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3840t⟩
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  decide +kernel
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 15422971537
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c3d3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fcff2f0f8332f3f7ffd33cbcfe
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 15422971577
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f0f3c3d
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 15422979217
noncomputable def c3843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3e03ffc3d0cc80c100c3c0130f4cf2
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3843t⟩
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  decide +kernel
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 16126995217
noncomputable def c3844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c3c30f004c3d
noncomputable def c3844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc3333c8c3ef0fbc3f
noncomputable def c3844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3844tl c3844tr
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3844t⟩
theorem c3844tl_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tl.values = true := by
  decide +kernel
theorem c3844tr_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tr.values = true := by
  decide +kernel
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3844tl c3844tr (by decide +kernel) c3844tl_closed c3844tr_closed
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 15423011237
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fccf23ccbf32f3c8332c307c3df330030c030ccc0307332
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 15423011257
noncomputable def c3846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dc3f40c10f0703d3fc0ccc00c0cf00fc0fcc
noncomputable def c3846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf20ff73fdfff4ff2
noncomputable def c3846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3846tl c3846tr
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846tl_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tl.values = true := by
  decide +kernel
theorem c3846tr_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846tr.values = true := by
  decide +kernel
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3846tl c3846tr (by decide +kernel) c3846tl_closed c3846tr_closed
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 15423011337
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33fc33233cbc3e0307c3d00c030c3333f3d
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 15423011357
noncomputable def c3848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d0cf7f3d3f300c100c00f033303c1
noncomputable def c3848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3fbffe33ffc3e0cc8cf23fcbf3e
noncomputable def c3848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3848tl c3848tr
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3848t⟩
theorem c3848tl_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tl.values = true := by
  decide +kernel
theorem c3848tr_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848tr.values = true := by
  decide +kernel
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3848tl c3848tr (by decide +kernel) c3848tl_closed c3848tr_closed
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 15423011437
noncomputable def c3849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33fc332f0f4cfdf3f4cf2
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tl.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tr.values = true := by
  decide +kernel
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 15423011497
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7cfc00c00fc33f3c01
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33c8c3ef0fbc3f
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 15423011537
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c1f0f43fc00c03f033f0ffc
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 15423011557
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f07c3df3f4ffc00c03f033f00c1
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 15423019217
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7c3d00c00c10f04cfd
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e0cc8cf23fcbcfe
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 15807027217
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbcfd3ff7ffdf0f7f3d00c03300304cfd
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffffe0f0ccfff3f83fef0fbf3e33f8ffe
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 16447027217
noncomputable def c3855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbcfd3ff7ffd0f07c3d00c03f00304cfd
noncomputable def c3855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f8cfef3fbffe
noncomputable def c3855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3855tl c3855tr
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855tl_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tl.values = true := by
  decide +kernel
theorem c3855tr_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tr.values = true := by
  decide +kernel
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3855tl c3855tr (by decide +kernel) c3855tl_closed c3855tr_closed
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 18046883257
noncomputable def c3856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c8f0c1fc3070001000c3c030f003000c1
noncomputable def c3856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8333ecccf830f23c0cbf03200cc8f03e
noncomputable def c3856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c3856tll c3856tlr
noncomputable def c3856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3ff3cff3f3ffccffcc3fc0cff0f3fff33fcccfcf33f3c0fff0033c30ff0c30ccfc30ff
noncomputable def c3856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3856tl c3856tr
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c3856t⟩
theorem c3856tll_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tll.values = true := by
  decide +kernel
theorem c3856tlr_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tlr.values = true := by
  decide +kernel
theorem c3856tl_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c3856tll c3856tlr (by decide +kernel) c3856tll_closed c3856tlr_closed
theorem c3856tr_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856tr.values = true := by
  decide +kernel
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 2) c3856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3856tl c3856tr (by decide +kernel) c3856tl_closed c3856tr_closed
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 18046883457
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333e3ccfbc03e00cc830f23c0f800c13c307c03c000c3c030cc007f0c1
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcff0c3fc0cff0f3fc333f3ccfff0c3fc00cf0c33c0fff33f
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 2) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 18110883217
noncomputable def c3858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc03f0ffc320cc80c100c300130c8cf2
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3858t⟩
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  decide +kernel
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 18366883237
noncomputable def c3859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0c0cf03333000c30300cc30f0
noncomputable def c3859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc8fc10304cc1f307fc1
noncomputable def c3859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3859tll c3859tlr
noncomputable def c3859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3fc0c0c3f30fffe3cfbf3ef3fbc03
noncomputable def c3859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c3859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3859trl c3859trr
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3859t⟩
theorem c3859tll_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tll.values = true := by
  decide +kernel
theorem c3859tlr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tlr.values = true := by
  decide +kernel
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3859tll c3859tlr (by decide +kernel) c3859tll_closed c3859tlr_closed
theorem c3859trl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859trl.values = true := by
  decide +kernel
theorem c3859trr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859trr.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3859trl c3859trr (by decide +kernel) c3859trl_closed c3859trr_closed
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 18366883337
noncomputable def c3860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc03f0fc0c10cc8c0c00c000cf030cf2
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3860t⟩
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  decide +kernel
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 18366883377
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0cc8cf200f8f0cfc30c0c00c0330f0300c1
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcf3ffcfc0fff30cc3ff00ff03030fc3f
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 18366883397
noncomputable def c3862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fc03f300fc0330ffc3e0cc8cf2f0300300030c0c0304003
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3862t⟩
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  decide +kernel
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 18366883457
noncomputable def c3863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef00fc3f33c80c10ccbc3c00c0c3cf004c3e
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3863t⟩
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  decide +kernel
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 18366883537
noncomputable def c3864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c3864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff3fbffe33c8ff2f0fbc03
noncomputable def c3864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3864tl c3864tr
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3864t⟩
theorem c3864tl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tl.values = true := by
  decide +kernel
theorem c3864tr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tr.values = true := by
  decide +kernel
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3864tl c3864tr (by decide +kernel) c3864tl_closed c3864tr_closed
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 18366883577
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8cfef0f8cf23fcbf3e0304f3cfcf0c3c00c0330f0f0332
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3c3ff0ff03fffbc03f30fc3f
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 18366883597
noncomputable def c3866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc33233cbc3c00c0c3c0307c3e
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3866t⟩
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  decide +kernel
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 18686899217
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf33403203070c100c3c30000700d
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef0cfc3ffcc8cf20ccb3323ccbcf2
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 18686915217
noncomputable def c3868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f334332cccb0c100c3c300304ccd
noncomputable def c3868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ffc3f33fcc3333cbcf2f0fbc33
noncomputable def c3868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3868tl c3868tr
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3868t⟩
theorem c3868tl_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tl.values = true := by
  decide +kernel
theorem c3868tr_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868tr.values = true := by
  decide +kernel
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3868tl c3868tr (by decide +kernel) c3868tl_closed c3868tr_closed
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 18686939217
noncomputable def c3869tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cea000ec94000421081d00016c6207400042102010000000060275480001800000000c8040006310201
noncomputable def c3869tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b5f88420f5ef7c21083d01db88420f4ed7c21083d000f08420d4003e21083501db08420f5af7c21083d
noncomputable def c3869tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146007268133) c3869tlll c3869tllr
noncomputable def c3869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x18810e08000006438200010810e080798076c556bde3b63135ef78ed8c4d7be601db155ef7db1883d3b5f6c620f5af7db1883d6bdf8c420f5ef7e21083d01db8c420f4ed7e31083d7bdf8c420f40038ed8c4d
noncomputable def c3869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853246998589) c3869tll c3869tlr
noncomputable def c3869trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6bdf0841f08076c2107c23b5f0841f08003e2106927bde00016380038003692000f0841a48003e310692
noncomputable def c3869trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bdf8c41f08ed7e3107c26bdf8c41f09ef7e2107c201db8841f08ed7e2107c26bdf8841f08076e3107c2
noncomputable def c3869trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091350978) c3869trll c3869trlr
noncomputable def c3869trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde002e6fc003800b9b76bde002e6fc0798000aaf3cea000120df3a80004837be60002abdaf78ed87e27bde01d9f88ed78ed87e27bde000df68ed7db187c26bdf6c61f09ef7db187c26bde01d9f89ef78ed87e2
noncomputable def c3869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31905122242) c3869trl c3869trr
noncomputable def c3869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602958) c3869tl c3869tr
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb6303b6003b6310c42108400018000), (unpackWindows 10 3 5 0x1f3a9e757be603cdef7b5ef3b5e03b40038000), c3869t⟩
theorem c3869tlll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tlll.values = true := by
  decide +kernel
theorem c3869tllr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tllr.values = true := by
  decide +kernel
theorem c3869tll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146007268133) c3869tlll c3869tllr (by decide +kernel) c3869tlll_closed c3869tllr_closed
theorem c3869tlr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tlr.values = true := by
  decide +kernel
theorem c3869tl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853246998589) c3869tll c3869tlr (by decide +kernel) c3869tll_closed c3869tlr_closed
theorem c3869trll_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trll.values = true := by
  decide +kernel
theorem c3869trlr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trlr.values = true := by
  decide +kernel
theorem c3869trl_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091350978) c3869trll c3869trlr (by decide +kernel) c3869trll_closed c3869trlr_closed
theorem c3869trr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869trr.values = true := by
  decide +kernel
theorem c3869tr_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31905122242) c3869trl c3869trr (by decide +kernel) c3869trl_closed c3869trr_closed
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 2) c3869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602958) c3869tl c3869tr (by decide +kernel) c3869tl_closed c3869tr_closed
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 18686979217
noncomputable def c3870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f40c100c3c30f007c3d
noncomputable def c3870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c3870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3870tl c3870tr
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3870t⟩
theorem c3870tl_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tl.values = true := by
  decide +kernel
theorem c3870tr_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870tr.values = true := by
  decide +kernel
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3870tl c3870tr (by decide +kernel) c3870tl_closed c3870tr_closed
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 18686987217
noncomputable def c3871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3871t⟩
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  decide +kernel
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 18686995217
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc33f0ffcfd0cc80c100c3c3033f4cf2
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 18687019217
noncomputable def c3873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c3873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fcbc3ef3fbc3f
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  decide +kernel
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 18687027217
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf0333c0f833fe3cffbf0fd00cc800c1000c3f0303c3f430f2
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc30ff3c3fcf3ff
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 2) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 18687035217
noncomputable def c3875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  decide +kernel
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 18750883217
noncomputable def c3876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fccf230f80c100c3c010ccbc3e
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3876t⟩
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 1) c3876t.values = true := by
  decide +kernel
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 19006883237
noncomputable def c3877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0c10ccbccc00c300c33300c1
noncomputable def c3877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3efcc8cf2f3cbc33
noncomputable def c3877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3877tl c3877tr
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3877t⟩
theorem c3877tl_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tl.values = true := by
  decide +kernel
theorem c3877tr_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877tr.values = true := by
  decide +kernel
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3877tl c3877tr (by decide +kernel) c3877tl_closed c3877tr_closed
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 19006883277
noncomputable def c3878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfec0fbc3e33c83c10cc8ff2ff303cc3f30ccc00c03f0f3300c1
noncomputable def c3878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcff3ffcccfff3cfc3333cf3fef3f83fefff83f3
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3878t⟩
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tl.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878tr.values = true := by
  decide +kernel
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 1) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 19006883337
noncomputable def c3879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8cf2ff33ccc3f300c1fc3030c3c30c0c00c000cf030ccc
noncomputable def c3879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccfcfef0fbf3efffbff3
noncomputable def c3879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3879tl c3879tr
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3879t⟩
theorem c3879tl_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tl.values = true := by
  decide +kernel
theorem c3879tr_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879tr.values = true := by
  decide +kernel
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3879tl c3879tr (by decide +kernel) c3879tl_closed c3879tr_closed
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 19006883377
noncomputable def c3880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e3fc833233cbc3e0304fccff30ccc00c03f0f3303c1
noncomputable def c3880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff33fffbc3303cfc3f
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3880t⟩
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tl.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880tr.values = true := by
  decide +kernel
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 1) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 19006883397
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfef0fbf3e33c83c10cc8ff2ff303cc3f30ccc00c00f0f3300c1
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcfcf33fcff33f0cc33333cfc3f
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 1) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 19006883537
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc333fcbc3ef3fbc3f
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 1) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 19006883577
noncomputable def c3883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef3f833233c8ff2f3f00c100c03f033f03c1
noncomputable def c3883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f3ffbffef0cccff
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3883t⟩
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tl.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883tr.values = true := by
  decide +kernel
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 1) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 19006883597
noncomputable def c3884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0f833233cbcfc00c0cfc0307c33
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3884t⟩
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 1) c3884t.values = true := by
  decide +kernel
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 20542883237
noncomputable def c3885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f83cc00c000c03300c1
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3885t⟩
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 1) c3885t.values = true := by
  decide +kernel
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 20542891257
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33403203070c10334fccff303cc00c000ccf30001
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 1) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 20542899257
noncomputable def c3887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334032c30400d0337fcc00073cc00c03cc3f300c1
noncomputable def c3887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3887t⟩
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tl.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887tr.values = true := by
  decide +kernel
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 1) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 20542915257
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f040cd0f343cc00c00f00fc00c1
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe3fcbc3ef3f803f
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 1) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 20542931257
noncomputable def c3889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03040cd00c03300f30332
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3889t⟩
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 1) c3889t.values = true := by
  decide +kernel
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 20542947257
noncomputable def c3890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f80cd00c03cc0304332
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3890t⟩
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 1) c3890t.values = true := by
  decide +kernel
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 20542971257
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f700103070c1cf30fcc00c0c0c0f33fcc
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf2f0f8cff3ccbf32f0c8332ccc8cf2
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 1) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 20542979257
noncomputable def c3892tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x7e17c0000384406a100001f2d00001764d1005a85f000004010000000031004985f00000e110000045d935a0069539764d4801a84e5d93520000064b75a1c0000000000c00000000b75a1c01a54e5d9489006a13976527c
noncomputable def c3892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x214a100039f5d85f84000e7d75526100039f5d5498400047d7617e100011f5d55284000e7d75285f00000e397e17c000038e406953976493501a84e5d97cb40695117649352617c000038e4001a5d935555
noncomputable def c3892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7288852471597) c3892tll c3892tlr
noncomputable def c3892trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x70000d1120001d764d4448000064d1070200069764d56140000003107020074400002c39a85f00e5e16500068000b85d5a55200e5e1656a17c01178595a54900e5e1656a14803978594001a5d92e175
noncomputable def c3892trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a85200e5d9876a17c0397661da54900e5d9870001d764b751c001a0045d987695480397661e14a10003977e85f84000e5df952610003977e00744e5d92cd806a10001177e55284000e5df800070002dd47
noncomputable def c3892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1997452757814) c3892trl c3892trr
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463207932485989) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xe5d91176403970045c000e5d935764b0002c00040000c0000), (unpackWindows 13 3 6 0x217e101a8614a15528552616a17c001a01a55a85269549a5490001c0000), c3892t⟩
theorem c3892tll_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tll.values = true := by
  decide +kernel
theorem c3892tlr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tlr.values = true := by
  decide +kernel
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7288852471597) c3892tll c3892tlr (by decide +kernel) c3892tll_closed c3892tlr_closed
theorem c3892trl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892trl.values = true := by
  decide +kernel
theorem c3892trr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892trr.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1997452757814) c3892trl c3892trr (by decide +kernel) c3892trl_closed c3892trr_closed
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463207932485989) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 20542987257
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83fd0cc8cf203043c100c03f00f300fd
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 1) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 20543011257
noncomputable def c3894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe0ff43c103f43cc00c03f00304332
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3894t⟩
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  decide +kernel
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 20543019257
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8ff2f0fbffe0cc80fd0ff40c100c03cc0f04cf2
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 20543027257
noncomputable def c3896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203f43fd0cc80c100c03f00f303c1
noncomputable def c3896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0fffcfe3fcbc3e33f8ffe
noncomputable def c3896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3896tl c3896tr
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896tl_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tl.values = true := by
  decide +kernel
theorem c3896tr_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896tr.values = true := by
  decide +kernel
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3896tl c3896tr (by decide +kernel) c3896tl_closed c3896tr_closed
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 20606883277
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c833200c80c1c304c323f303cccf300cc00c000cc333fcc
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff0ccffcf0f0c30f0cfc3c3fbc3e03fbcf2fcc8cf200f80c3
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 20734883277
noncomputable def c3898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0f0c33200c03cc0304cf2
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  decide +kernel
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 20798883277
noncomputable def c3899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc80c100c03f00f303c1
noncomputable def c3899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c3f3f83fefff80ff
noncomputable def c3899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3899tl c3899tr
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899tl_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tl.values = true := by
  decide +kernel
theorem c3899tr_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899tr.values = true := by
  decide +kernel
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3899tl c3899tr (by decide +kernel) c3899tl_closed c3899tr_closed
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 20926883277
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fe03fbcfefffbc3e33c8ff203040300cc03cc0ccbf3e
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 21054883277
noncomputable def c3901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03cc0cc80fe
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  decide +kernel
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 21118883277
noncomputable def c3902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf8ff2f0f833200c03cc0304cf2
noncomputable def c3902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fc003f3f83fefff8303
noncomputable def c3902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3902tl c3902tr
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902tl_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tl.values = true := by
  decide +kernel
theorem c3902tr_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902tr.values = true := by
  decide +kernel
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3902tl c3902tr (by decide +kernel) c3902tl_closed c3902tr_closed
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 21246883277
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c8332c0c80c1c304c323f303cccf30ccc00c3c0cf333fcc
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcfcf30fccff3c3fbc3e03fbcf2fcc8cf2c0f8cf3
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 21374883277
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0cc8cf23fc80c100c03f00f303c1
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 21438883277
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0fcc33200c03cc0304cf2
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 21566883277
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fe03fbcfefff8ff20cc8cf203040300fc03cc0f07c3e
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 21630883277
noncomputable def c3907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ff80fef3fbffe3fc833233c80c100c03cc0f07c3e
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  decide +kernel
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 21694883277
noncomputable def c3908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf20fc8ff203043c100c03f00f30332
noncomputable def c3908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c3908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3908tl c3908tr
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908tl_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tl.values = true := by
  decide +kernel
theorem c3908tr_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908tr.values = true := by
  decide +kernel
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3908tl c3908tr (by decide +kernel) c3908tl_closed c3908tr_closed
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 21758883277
noncomputable def c3909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f3f0f8cf23fc80c100c03cc0cc80fe
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3909t⟩
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 1) c3909t.values = true := by
  decide +kernel
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 20542883297
noncomputable def c3910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f80ff33c83c10cc83cc00c03f00304ff2
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  decide +kernel
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 20542883337
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c83cc00c03300304ff2
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 20542891357
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f203cc83f32030c80fc103c34033203c040fcc0ff300ff0000c003f000f3000c1
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff0c3fcfffeffff833ff3cff8f0fefc3f8fff23cfc83ff23c0fbf3fe
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 2) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 20542899357
noncomputable def c3913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c323c373c10c37f0dc3043010304fcc00c03ccff303c1
noncomputable def c3913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffcfefffbcfff0f8ff2ffc8cf23ccbf32f3cbf3e
noncomputable def c3913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3913tl c3913tr
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3913t⟩
theorem c3913tl_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tl.values = true := by
  decide +kernel
theorem c3913tr_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913tr.values = true := by
  decide +kernel
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3913tl c3913tr (by decide +kernel) c3913tl_closed c3913tr_closed
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 20542907357
noncomputable def c3914tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0d03c0400c103f040fcc000c00ff000f303fcc
noncomputable def c3914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc833f23cfc830f200cc80f320fcc803f2
noncomputable def c3914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c3914tll c3914tlr
noncomputable def c3914trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffe0cff8f3fefcff8f0fe3ffc8f03e0c3fbf0fe
noncomputable def c3914trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffc0fff0fffc33ffffff830ff00ffcf3ff
noncomputable def c3914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c3914trl c3914trr
noncomputable def c3914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c3914tl c3914tr
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3914t⟩
theorem c3914tll_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tll.values = true := by
  decide +kernel
theorem c3914tlr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tlr.values = true := by
  decide +kernel
theorem c3914tl_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c3914tll c3914tlr (by decide +kernel) c3914tll_closed c3914tlr_closed
theorem c3914trl_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914trl.values = true := by
  decide +kernel
theorem c3914trr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914trr.values = true := by
  decide +kernel
theorem c3914tr_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c3914trl c3914trr (by decide +kernel) c3914trl_closed c3914trr_closed
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 2) c3914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c3914tl c3914tr (by decide +kernel) c3914tl_closed c3914tr_closed
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 20542931357
noncomputable def c3915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4fccff33c0c00c000c30303cc
noncomputable def c3915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8f0dfc37c0d030400d303430d
noncomputable def c3915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c3915tll c3915tlr
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33ffff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3915t⟩
theorem c3915tll_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tll.values = true := by
  decide +kernel
theorem c3915tlr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tlr.values = true := by
  decide +kernel
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c3915tll c3915tlr (by decide +kernel) c3915tll_closed c3915tlr_closed
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 20542939357
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32fc340320c34c0df034f0d03040010c04fcc00c03ccff3000d
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 20542947357
noncomputable def c3917tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3203c340c3200cc80f01000c003cc0ff3000c1
noncomputable def c3917tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffffffff830ff3cffff0fe3cfc8fff23c0fbf3fe
noncomputable def c3917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3917tl c3917tr
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3917t⟩
theorem c3917tl_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917tl.values = true := by
  decide +kernel
theorem c3917tr_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917tr.values = true := by
  decide +kernel
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 2) c3917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3917tl c3917tr (by decide +kernel) c3917tl_closed c3917tr_closed
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 20542971357
noncomputable def c3918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3333ccc0f30ff000c0cf0f3c3ff0
noncomputable def c3918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4f3d0c040c10cf7f3d
noncomputable def c3918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3918tll c3918tlr
noncomputable def c3918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f3230cbc320ccbf32
noncomputable def c3918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffef0fbf3ef3f8cff
noncomputable def c3918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3918trl c3918trr
noncomputable def c3918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3918tl c3918tr
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3918t⟩
theorem c3918tll_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tll.values = true := by
  decide +kernel
theorem c3918tlr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tlr.values = true := by
  decide +kernel
theorem c3918tl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3918tll c3918tlr (by decide +kernel) c3918tll_closed c3918tlr_closed
theorem c3918trl_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918trl.values = true := by
  decide +kernel
theorem c3918trr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918trr.values = true := by
  decide +kernel
theorem c3918tr_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3918trl c3918trr (by decide +kernel) c3918trl_closed c3918trr_closed
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3918tl c3918tr (by decide +kernel) c3918tl_closed c3918tr_closed
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 20542987357
noncomputable def c3919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320cc80323cf7f3d30c83010304fcc00c03ccff3033d
noncomputable def c3919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff3fbffef3ffff2f0fbcf2fcc8cf23fcbf3e
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3919t⟩
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tl.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tr.values = true := by
  decide +kernel
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 20543011357
noncomputable def c3920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbf3d00c833d03043c13cf7fcc0f30fcc333003003c00ccf330301
noncomputable def c3920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3920tl c3920tr
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3920t⟩
theorem c3920tl_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tl.values = true := by
  decide +kernel
theorem c3920tr_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920tr.values = true := by
  decide +kernel
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3920tl c3920tr (by decide +kernel) c3920tl_closed c3920tr_closed
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 20543019357
noncomputable def c3921tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c10f07fcc00c03cc3f30301
noncomputable def c3921tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff7cfdfcf40fd33f43fd
noncomputable def c3921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3921tll c3921tlr
noncomputable def c3921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33ffff2f3c8ff2fccbc320cc8f3233cbc3e
noncomputable def c3921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3921tl c3921tr
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3921t⟩
theorem c3921tll_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tll.values = true := by
  decide +kernel
theorem c3921tlr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tlr.values = true := by
  decide +kernel
theorem c3921tl_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3921tll c3921tlr (by decide +kernel) c3921tll_closed c3921tlr_closed
theorem c3921tr_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921tr.values = true := by
  decide +kernel
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3921tl c3921tr (by decide +kernel) c3921tl_closed c3921tr_closed
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 20543027357
noncomputable def c3922tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d03c0400c103f040fcc000c003f000f303fcc
noncomputable def c3922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20f3c833f23cfc830f200cc80f320fcc80cf2
noncomputable def c3922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c3922tll c3922tlr
noncomputable def c3922trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fe3f3fbfcfe3cff8f0fe3c0f83f3e3fcfbf0fe
noncomputable def c3922trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff0fffc3cffffff830ff033fc33ff
noncomputable def c3922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c3922trl c3922trr
noncomputable def c3922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3922tl c3922tr
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3922t⟩
theorem c3922tll_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tll.values = true := by
  decide +kernel
theorem c3922tlr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tlr.values = true := by
  decide +kernel
theorem c3922tl_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c3922tll c3922tlr (by decide +kernel) c3922tll_closed c3922tlr_closed
theorem c3922trl_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922trl.values = true := by
  decide +kernel
theorem c3922trr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922trr.values = true := by
  decide +kernel
theorem c3922tr_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c3922trl c3922trr (by decide +kernel) c3922trl_closed c3922trr_closed
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 2) c3922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3922tl c3922tr (by decide +kernel) c3922tl_closed c3922tr_closed
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 20542883377
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf200c03cc0304ff2
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 20606883397
noncomputable def c3924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0c0ccfff3f8ff2f0fbffe0cc80c10f043f000c00f00f30cf2
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3924t⟩
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  decide +kernel
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 20670883397
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0c0c33233c80c100c03cc0f04ff2
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 20734883397
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80f233c83f203043c100c03f00f30332
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbffef0f8cfef3f8303
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 20798883397
noncomputable def c3927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff20f300c100c00f00fc03c1
noncomputable def c3927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3c3fff8303030c03f
noncomputable def c3927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3927tl c3927tr
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927tl_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tl.values = true := by
  decide +kernel
theorem c3927tr_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927tr.values = true := by
  decide +kernel
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3927tl c3927tr (by decide +kernel) c3927tl_closed c3927tr_closed
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 20926883397
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0c0ccf23fc80c100c03cc0ccbc3e
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 20990883397
noncomputable def c3929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccbc320cc803203043c130cbfcc0f30fcc333003003c00ccf330001
noncomputable def c3929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33ffffefcfbcfeffc8cf2f3c8ff2f0f8303
noncomputable def c3929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3929tl c3929tr
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3929t⟩
theorem c3929tl_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tl.values = true := by
  decide +kernel
theorem c3929tr_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929tr.values = true := by
  decide +kernel
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3929tl c3929tr (by decide +kernel) c3929tl_closed c3929tr_closed
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 21054883397
noncomputable def c3930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c320f04032f0cbfcc0f30fcc333003003c00ccf3300c1
noncomputable def c3930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccfffffbf3ef3fbff2f3c8ff2f0f8303
noncomputable def c3930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3930tl c3930tr
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3930t⟩
theorem c3930tl_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tl.values = true := by
  decide +kernel
theorem c3930tr_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930tr.values = true := by
  decide +kernel
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3930tl c3930tr (by decide +kernel) c3930tl_closed c3930tr_closed
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 21118883397
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff000fcfefff8303f0f8cf23fc80c100c03cc0ccbf3e
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 21374883397
noncomputable def c3932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0ccccf23fc80c100c03cc0ccbc3e
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3932t⟩
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  decide +kernel
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 21438883397
noncomputable def c3933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3e0cc8cf23fc8fcc0304ccc00c00f00f303c1
noncomputable def c3933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3ffff833333cc33f
noncomputable def c3933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3933tl c3933tr
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933tl_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tl.values = true := by
  decide +kernel
theorem c3933tr_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933tr.values = true := by
  decide +kernel
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3933tl c3933tr (by decide +kernel) c3933tl_closed c3933tr_closed
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 21566883397
noncomputable def c3934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccccfff3fbc3efcfbffe33c83c10cc83cc00c00f00304ff2
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  decide +kernel
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 21630883397
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0ccccf23fc80c100c03cc0ccbc3e
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 21694883397
noncomputable def c3936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc80f233c80c100c03f00f303c1
noncomputable def c3936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ccc0ff33ffcfef0f8f3efcfbffe
noncomputable def c3936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3936tl c3936tr
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3936t⟩
theorem c3936tl_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tl.values = true := by
  decide +kernel
theorem c3936tr_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936tr.values = true := by
  decide +kernel
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3936tl c3936tr (by decide +kernel) c3936tl_closed c3936tr_closed
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 21758883397
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ccfcfefff80f3f0f8cf23fc80c100c03cc0ccbf3e
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 20542891437
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03073fcf3f03fc3ff303cf0f3c3000c0c3000f0cfc
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8ccd03370cdf334f32
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 20542899437
noncomputable def c3939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034ccd0307ffc00070c1cff3cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8c3200cb032f0c8f32
noncomputable def c3939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3939tl c3939tr
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3939t⟩
theorem c3939tl_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tl.values = true := by
  decide +kernel
theorem c3939tr_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939tr.values = true := by
  decide +kernel
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3939tl c3939tr (by decide +kernel) c3939tl_closed c3939tr_closed
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 20542915437
noncomputable def c3940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc3cf000c3c3033c03f0
noncomputable def c3940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343c13337ffcf3f03fc3ff00c1
noncomputable def c3940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3940tll c3940tlr
noncomputable def c3940trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffbc3ef3f8cf23f37fcd0cc8ff2
noncomputable def c3940trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c3940trl c3940trr
noncomputable def c3940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3940tl c3940tr
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3940t⟩
theorem c3940tll_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tll.values = true := by
  decide +kernel
theorem c3940tlr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tlr.values = true := by
  decide +kernel
theorem c3940tl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3940tll c3940tlr (by decide +kernel) c3940tll_closed c3940tlr_closed
theorem c3940trl_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940trl.values = true := by
  decide +kernel
theorem c3940trr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940trr.values = true := by
  decide +kernel
theorem c3940tr_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c3940trl c3940trr (by decide +kernel) c3940trl_closed c3940trr_closed
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3940tl c3940tr (by decide +kernel) c3940tl_closed c3940tr_closed
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 20542931437
noncomputable def c3941tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c3941tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0cf0f3cfcf3cfc
noncomputable def c3941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3941tll c3941tlr
noncomputable def c3941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffefcfbcfe33fcff20cc8cf23f34ccdf3343cdff37c3e
noncomputable def c3941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3941tl c3941tr
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3941t⟩
theorem c3941tll_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tll.values = true := by
  decide +kernel
theorem c3941tlr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tlr.values = true := by
  decide +kernel
theorem c3941tl_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3941tll c3941tlr (by decide +kernel) c3941tll_closed c3941tlr_closed
theorem c3941tr_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941tr.values = true := by
  decide +kernel
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3941tl c3941tr (by decide +kernel) c3941tl_closed c3941tr_closed
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 20542939437
noncomputable def c3942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c3942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0dfff00010307c0d
noncomputable def c3942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3942tll c3942tlr
noncomputable def c3942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230cbc323f37fcd00c8332
noncomputable def c3942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfeffcbc3efcfbffe
noncomputable def c3942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3942trl c3942trr
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3942t⟩
theorem c3942tll_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tll.values = true := by
  decide +kernel
theorem c3942tlr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tlr.values = true := by
  decide +kernel
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3942tll c3942tlr (by decide +kernel) c3942tll_closed c3942tlr_closed
theorem c3942trl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trl.values = true := by
  decide +kernel
theorem c3942trr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942trr.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3942trl c3942trr (by decide +kernel) c3942trl_closed c3942trr_closed
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 20542947437
noncomputable def c3943tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf030fcfccf3f03c3ccf0ff3cfffc003f0fcfc3f0f0000c3f030ff3c0f03c
noncomputable def c3943tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc13fff00ffc0fff3fffc3cff003fc0cff0fcfcfc3f03cfcff3f3f3fc
noncomputable def c3943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c3943tll c3943tlr
noncomputable def c3943trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf8f33e0ffc83cf20cfc8f03e03ccbffcd00ccbf3cdfc334f3cd3ff3430f2
noncomputable def c3943trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff3f3fc0cff0f3fffcff3fff8fcfe3cffbff3e0fcf8ff3e3c3f830ff
noncomputable def c3943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c3943trl c3943trr
noncomputable def c3943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c3943tl c3943tr
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c3943t⟩
theorem c3943tll_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tll.values = true := by
  decide +kernel
theorem c3943tlr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tlr.values = true := by
  decide +kernel
theorem c3943tl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c3943tll c3943tlr (by decide +kernel) c3943tll_closed c3943tlr_closed
theorem c3943trl_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trl.values = true := by
  decide +kernel
theorem c3943trr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943trr.values = true := by
  decide +kernel
theorem c3943tr_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c3943trl c3943trr (by decide +kernel) c3943trl_closed c3943trr_closed
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 2) c3943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c3943tl c3943tr (by decide +kernel) c3943tl_closed c3943tr_closed
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 20542955437
noncomputable def c3944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c3944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07ffc03043fc03f0cfcf3f0ffc
noncomputable def c3944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3944tll c3944tlr
noncomputable def c3944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf8ff2f0f8332f334fcdff34cf2
noncomputable def c3944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ffff833f3cfccff
noncomputable def c3944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3944trl c3944trr
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3944t⟩
theorem c3944tll_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tll.values = true := by
  decide +kernel
theorem c3944tlr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tlr.values = true := by
  decide +kernel
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3944tll c3944tlr (by decide +kernel) c3944tll_closed c3944tlr_closed
theorem c3944trl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trl.values = true := by
  decide +kernel
theorem c3944trr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trr.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3944trl c3944trr (by decide +kernel) c3944trl_closed c3944trr_closed
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 20542971437
noncomputable def c3945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3945t⟩
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  decide +kernel
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 20542979437
noncomputable def c3946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1f0f7c013ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2f3f43323fcbcfe
noncomputable def c3946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3946tl c3946tr
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3946t⟩
theorem c3946tl_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tl.values = true := by
  decide +kernel
theorem c3946tr_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946tr.values = true := by
  decide +kernel
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3946tl c3946tr (by decide +kernel) c3946tl_closed c3946tr_closed
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 20542987437
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 20542995437
noncomputable def c3948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccf233f7cfd0ccbc3e
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3948t⟩
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tl.values = true := by
  decide +kernel
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tr.values = true := by
  decide +kernel
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 20543011437
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc33233f7cfd33cbffc0ff0ffc33f0030f0c3c3cf3f00c1
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 20543019437
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cfff3fcff2f0f83323ff7ffd33cbcfe
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 20543027437
noncomputable def c3951tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c000c3f03003fc3f03c
noncomputable def c3951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f07fffc003043ffc3cff3f3fc03ff0fffc
noncomputable def c3951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3951tll c3951tlr
noncomputable def c3951trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fe0ffc8f03e3c3f830f2fc3f4033203cc833f2
noncomputable def c3951trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc33fffcff8fffe0c3fc0fff
noncomputable def c3951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3951trl c3951trr
noncomputable def c3951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3951tl c3951tr
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3951t⟩
theorem c3951tll_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tll.values = true := by
  decide +kernel
theorem c3951tlr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tlr.values = true := by
  decide +kernel
theorem c3951tl_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3951tll c3951tlr (by decide +kernel) c3951tll_closed c3951tlr_closed
theorem c3951trl_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951trl.values = true := by
  decide +kernel
theorem c3951trr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951trr.values = true := by
  decide +kernel
theorem c3951tr_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3951trl c3951trr (by decide +kernel) c3951trl_closed c3951trr_closed
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 2) c3951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3951tl c3951tr (by decide +kernel) c3951tl_closed c3951tr_closed
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 20543035437
noncomputable def c3952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c3952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0fbcfe0cc8cf23fcbffe
noncomputable def c3952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3952tl c3952tr
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3952t⟩
theorem c3952tl_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tl.values = true := by
  decide +kernel
theorem c3952tr_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tr.values = true := by
  decide +kernel
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3952tl c3952tr (by decide +kernel) c3952tl_closed c3952tr_closed
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 20542899457
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334032c30700d3337ffc00073fc00c03fc3ff00c1
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 20542915457
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0cc83c133343cd3fc03fc00c0cf00fc00c1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3fffffb03f3fcbc3ef3f80ff
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 20542939457
noncomputable def c3955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d333430d3037c0d3c340010304ffc00c03fcfff000d
noncomputable def c3955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3cbc3efcf8f32fccbc3200c8c320cc8cf2
noncomputable def c3955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3955tl c3955tr
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3955t⟩
theorem c3955tl_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tl.values = true := by
  decide +kernel
theorem c3955tr_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955tr.values = true := by
  decide +kernel
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3955tl c3955tr (by decide +kernel) c3955tl_closed c3955tr_closed
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 20542955457
noncomputable def c3956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ccd3f340c100c00f00ff03c1
noncomputable def c3956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33f33ffcfe3fcbc3efcfbffe
noncomputable def c3956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3956tl c3956tr
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956tl_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tl.values = true := by
  decide +kernel
theorem c3956tr_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956tr.values = true := by
  decide +kernel
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3956tl c3956tr (by decide +kernel) c3956tl_closed c3956tr_closed
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 20542971457
noncomputable def c3957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0f07c010307c3d3ff3cfc0ff03f000c3c30f0f3ffc
noncomputable def c3957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2fff43323fcbcfe
noncomputable def c3957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3957tl c3957tr
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3957t⟩
theorem c3957tl_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tl.values = true := by
  decide +kernel
theorem c3957tr_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957tr.values = true := by
  decide +kernel
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3957tl c3957tr (by decide +kernel) c3957tl_closed c3957tr_closed
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 20542979457
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd0f07c3d33f7ffcf0043fc00c03f03ff00c1
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3ef3f8ff20cc8cf230fbffe
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 20542987457
noncomputable def c3959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f8cfd00c03fc0304332
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  decide +kernel
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 20543011457
noncomputable def c3960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f8cfd00c03fc0304332
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  decide +kernel
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 20543019457
noncomputable def c3961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe3ff4cfd0ff40c100c03fc0f04332
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  decide +kernel
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 20543035457
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfe3fcbc3efff833233f4ffd03040300fc03fc0f04cf2
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 20542883477
noncomputable def c3963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff8ff20cc8cf203040300fc03fc0f07c3e
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  decide +kernel
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 20542883497
noncomputable def c3964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33cbc3e03040300ff0332
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3964t⟩
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  decide +kernel
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3965M : Machine 4 := unpackMachine4 20542883537
noncomputable def c3965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe3fcbc3efff83c10cc83fc00c03f00304cf2
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3965t⟩
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  decide +kernel
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 20542883557
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff833233c80c100c03fc0f04ff2
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 20542883577
noncomputable def c3967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833233c80c100c03f00ff03c1
noncomputable def c3967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3967tl c3967tr
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3967t⟩
theorem c3967tl_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tl.values = true := by
  decide +kernel
theorem c3967tr_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967tr.values = true := by
  decide +kernel
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3967tl c3967tr (by decide +kernel) c3967tl_closed c3967tr_closed
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 20606883597
noncomputable def c3968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0f0c33233c83fc00c00fc0304ff2
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  decide +kernel
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 20734883597
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03fc0cc80fe
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 20798883597
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3f3fbffe03fcff20cc8cf203040300fc03fc0f07c3e
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 20926883597
noncomputable def c3971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbf3ef3f83c33fc833233c83fc00c03300307c3e
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  decide +kernel
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 20990883597
noncomputable def c3972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c803230c83320307ffc0c043fc00c03f03ff03c1
noncomputable def c3972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffff3ef3fbff2f3c8ff2f0fbffe
noncomputable def c3972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3972tl c3972tr
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3972t⟩
theorem c3972tl_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tl.values = true := by
  decide +kernel
theorem c3972tr_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tr.values = true := by
  decide +kernel
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3972tl c3972tr (by decide +kernel) c3972tl_closed c3972tr_closed
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 21054883597
noncomputable def c3973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0f0ccf23fc80c100c03fc0ccbc3e
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3973t⟩
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  decide +kernel
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 21118883597
noncomputable def c3974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000fcfefff8303f0f8cf23fc80c100c03fc0ccbf3e
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3974t⟩
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  decide +kernel
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 21246883597
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe3fcbc3ef3f83f3
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 21374883597
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c80c100c03f00ff03c1
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 21438883597
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcccf23fc80c100c03fc0ccbc3e
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 21566883597
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f333c83c10cc83fc00c03f00304ff2
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 21630883597
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef0fbcfe0fcc33233c80c100c03fc0f04ff2
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 21694883597
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc80c100c03f00ff03c1
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 21758883597
noncomputable def c3981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcccf23fc80c100c03fc0ccbc3e
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  decide +kernel
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 21822891237
noncomputable def c3982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f80c100c000c03303cd
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  decide +kernel
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 21822891257
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf2f0f800d00c00cc03043cd
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 21822891297
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33cbc3e00fc3cd00c00cc0304332
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 21822891337
noncomputable def c3985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03043cd00c03300330332
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  decide +kernel
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 21822891377
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83cd00c00cc0304332
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 21822891437
noncomputable def c3987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd33370c1c3f00c1033703c30f3c3000c0c3000f00fc
noncomputable def c3987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcf2fcc8cf2f0f8332ccc8fcd0f373cdff34f32
noncomputable def c3987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3987tl c3987tr
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3987t⟩
theorem c3987tl_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tl.values = true := by
  decide +kernel
theorem c3987tr_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tr.values = true := by
  decide +kernel
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3987tl c3987tr (by decide +kernel) c3987tl_closed c3987tr_closed
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 21822891477
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f3433233c80c100c00fc0ff03c1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 21822891537
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cfff0f8cf23fcbcfe0f340c10f040fc00c03f00ff0332
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 21822891557
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3f8ff2f0fbffe0cc83c10f343fc00c00fc0304cf2
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 21822891577
noncomputable def c3991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f3433233c80c100c00fc0ff03c1
noncomputable def c3991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c3991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3991tl c3991tr
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991tl_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tl.values = true := by
  decide +kernel
theorem c3991tr_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tr.values = true := by
  decide +kernel
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3991tl c3991tr (by decide +kernel) c3991tl_closed c3991tr_closed
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 21822899217
noncomputable def c3992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340320f373cd3f3400d03340c100c0001c3070cd
noncomputable def c3992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c3992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3992tl c3992tr
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3992t⟩
theorem c3992tl_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tl.values = true := by
  decide +kernel
theorem c3992tr_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tr.values = true := by
  decide +kernel
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3992tl c3992tr (by decide +kernel) c3992tl_closed c3992tr_closed
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 22206907217
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fe03fbcfefffbc3e33c8ff20f340300cc00c10ccbf3e
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 22846907217
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fe03fbcfefff8ff20cc8cf20f040300fc00c10f37c3e
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 21822915217
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03ffcfefff8cff3fc833233c83c100c00c10f37c3e
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 21822931217
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff833233c80c100c03300f34ff2
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 21822939217
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32ff340320f34f0dfc34fcdf03400d303430100c0001030430d
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffffbf3ef3f8cffffcbcf23fcbf320cc8f3233cbc3e
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 21822947217
noncomputable def c3998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe0cc8cf200c00c10f34ff2
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3998t⟩
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  decide +kernel
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 21886955217
noncomputable def c3999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0c0ccfff3f8ff2f0fbffe0cc83c10f343f000c00f00304cf2
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3999t⟩
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  decide +kernel
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 22206955217
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffefcfbcfe0c0ccf23fc83cd00c00c10ccbc3e
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 22526955217
noncomputable def c4001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f833333c83cd0cc8ff000c0cf00304ff2
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4001t⟩
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  decide +kernel
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 22846955217
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccccfff3fbc3efcfbffe33c83cd0cc80c100c00f00f04ff2
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 21822971237
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3043fdcff7ccc00c300c33300c1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cbc3e33fff320ccb3323cc8cf2
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 21822971257
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff40fdc30703dc3f7cccc004c0c00c0c3033300c1
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cbcf2f0fb3323ccbc32fff4c320ccbf32
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 21822971337
noncomputable def c4005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fccf2f0fbf3e03043fd00c030c3330332
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  decide +kernel
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 21822971357
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33233cbc3e030433d00c0cf033303fd
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 21822971397
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3efcf833f0ff433200c0ccc0304cf2
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 21822971437
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc3323ff7ffd33cbcfd0304cfd33f0030f0c3c3cf3f03fd
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 21822971457
noncomputable def c4009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f40c10f04cfdfff3cfc3ff3c3c00c3c3033f3c01
noncomputable def c4009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff80fff3fcc3ef0f8cf2fff43323fcbcfe
noncomputable def c4009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4009tl c4009tr
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4009t⟩
theorem c4009tl_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tl.values = true := by
  decide +kernel
theorem c4009tr_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tr.values = true := by
  decide +kernel
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4009tl c4009tr (by decide +kernel) c4009tl_closed c4009tr_closed
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 21822971477
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83fd00c0cfc0304332
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 21822971537
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33ffc3e33c8ff2f3f83fd03043c10ff00300fc0cfc3ff0332
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 21822971557
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf2f0f83fd00c0cfc0304332
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 21822971597
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3f8ff2f0fbffe0cc83c10ff4ffc00c0cfc0304cf2
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 21822979217
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0ccbcfd0ff4ffd0f07c3d00c3c010304cfd
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff3fbffe3fc8c3ef0f80ff
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 21822987217
noncomputable def c4015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfef3fbffe3fc833233c83c100c00c10ff7c3e
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  decide +kernel
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 21822995217
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33cbc3e0ff40300304332
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 21823011217
noncomputable def c4017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe3fcbc3efff83fd0cc80c100c03f00f04cf2
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  decide +kernel
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 21823019217
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff833233c83c100c00c10ff4ff2
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 21823027217
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff8ff233c83f20ff403003043c10ccbc3e
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 22207035217
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbf3ef3f83c33fc833233c80c100c03300ff7c3e
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 22847035217
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbc3ef3f83f333c83fd0cc80c100c03f00f04ff2
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 23166883337
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fefcfbcfefff8ff20cc8cf20f300300cc00cc0307c3e
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 23166883537
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fef0fbcfefff8cf20f043320ff00300fc00fc0304ff2
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 23230931217
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fefcfbcfefff8ff20cc8cf203340300cc00c10f37c3e
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 23231011217
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3c333fc3fef0fbcfefff8cf20ff43320f040300fc00c103f4ff2
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 23486883217
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8cf23fc80c100c03300ccbf3e
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 23550883217
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8cf23ccbf32f3c8c32f0c80c100c030100c8332
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffc3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 23806883297
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0ccc3f30332
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff03f0ffbffe0fcf0ff
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 23806883337
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fefcfbcfefff8ff20cc8cf23f300300c30ccc0307c3e
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 23806883497
noncomputable def c4030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f23fcbc3e030433200c0cfc3ff0cf2
noncomputable def c4030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff8ffefff8cff
noncomputable def c4030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4030tl c4030tr
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030tl_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030tl.values = true := by
  decide +kernel
theorem c4030tr_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030tr.values = true := by
  decide +kernel
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4030tl c4030tr (by decide +kernel) c4030tl_closed c4030tr_closed
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 23806883537
noncomputable def c4031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c4031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fe3fcbc3ef3fbffe
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tl.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tr.values = true := by
  decide +kernel
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 24126883217
noncomputable def c4032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f33fc833233c80c100c03f00f07c3e
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  decide +kernel
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 24190883217
noncomputable def c4033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffef3f83fe0fcccf23fc83c100c00c10ccbc3e
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4033t⟩
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  decide +kernel
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 24446883337
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0f0cff20cc8cf20f300300cc00cc0307c3e
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 24446883537
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef0fbcfe0f0ccf20f043320ff00300fc00fc0304ff2
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 24510931217
noncomputable def c4036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0f0cff20cc8cf203340300cc00c10f37c3e
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4036t⟩
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  decide +kernel
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 24511011217
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef0fbcfe0f0ccf20ff43320f040300fc00c103f4ff2
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 24766883217
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fcfefff8cfff0f8cf23fc80c100c03300ccbf3e
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 24830883217
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c83323ccbf3200c8c3200c03010307c32
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fbffeffcbc3efcf83c3
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 25086883337
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffefcfbcfe0fccff20cc8cf23f300300c30ccc0307c3e
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 25086883497
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8cf23fc80c100c0cfc3ff0332
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f3f0ffcff
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 25086883537
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f043fc00c03f033f0ffc
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe3fcbc3ef3f83f3
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 25406883217
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cff3fc833233c80c100c03f00f07c3e
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 25470883217
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3f3fbffe33fccf23fc83c100c00c10ccbc3e
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
