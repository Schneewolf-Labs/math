import SchneewolfMath.BusyBeaver.BB4Partition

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
