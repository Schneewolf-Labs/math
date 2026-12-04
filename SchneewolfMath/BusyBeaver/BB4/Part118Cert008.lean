import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c768M : Machine 4 := unpackMachine4 20584233217
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc80404581176e00001745db8004580002010001ad5da408b700038c800000000601643800018000008d5da4000722ed8d0
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x458008d5d0617745d0d40458071c39000176c70e400222eda2d0001abb4805785800040d22c8000e4741858117435
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36622849) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad5d6d800201175b60009745d6d800223575b60117ad6b5748b200003820116046b574045dd1ad5d01168d6b574002000058e
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b5abaf0008046aebc0025d1abaf00088d6aebc8bc0008baf00308bb57180458072713000176d1c4c00c22e8baf
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600221693382) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18692869469) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6b5a46b5746808d6b5746af745c08ba2ed45d000200018000), (unpackWindows 6 3 5 0x8bc0018011645900020000), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36622849) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600221693382) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18692869469) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 21864233217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04c0d33043c1cf04c0103040f000c0c30c3c30c1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc303cc0cf03c0f80fec33703200fb0fe
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 168233217
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c0c803e0c0f0c10334c0100c0c3003070cd
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 232233237
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c13304c0c00c303030c0c01
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c03ec0c80f2c3cb03e
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 232233257
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c30700100c0c303030c01
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f0f200cb03203c803e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 232233277
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3cb03203c803e03340c1c304c0c00c0c3030070cd
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 232233297
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3030300c1
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c03ec0c80f2c3cb003
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 232233337
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1003300c00c303030c0c0c
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c0f8303cc0f0f2c33703203c803e
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 232233357
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd30040c100c0c3030330c1
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f30300f8003c0c80f2c3cb003
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 232233377
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c03e03cb0f2c0fb0cdc3040cd300403030c0c0c0307032
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 232233457
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c304c0100c0c3030f3c01
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0c03ec0c80f2c3c8303
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 232233497
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3030f00c1
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0303cb0f200f8303
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 232233557
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303c3cb03203c803e03340c1c304c3c00c0c3030070cd
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 1576233217
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 2856233217
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c0100c0c3000040c1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c0c803e0c0cf03
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 4136233217
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f30300f83033c0c03203370cd030403030c0c01c307032
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 7976233217
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc304cc10334c0100c303030c00c1
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f30300fb03e0c0cf03
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 9256233217
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c300004c01
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c3c30f303c0c803e0c0cf03
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 10536233217
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30f30300f83033c0c03203370cd030403030c0c01c307032
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 14376233217
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 15656233217
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 20776233217
noncomputable def c789tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1cbb48040005f976e8011200008040000003201225c002f30000772ebcc00000000060124380001800001ce5da4004483976e8
noncomputable def c789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1120e739740005d79d3901120073974044f2fce5d06937e5f8b41a4f397e2d0009cbb68953a48000e2d06920e5f8b40448179d39
noncomputable def c789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588947405085) c789tll c789tlr
noncomputable def c789trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11201c9c4c89d000b4e60035cbad3992e8000058f00080e5d2d80025f974b60113ce7397489200003820008000123800273974b6
noncomputable def c789trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dcbb614c0e85f975b703a1ce5d6dc897000384b00097e72e9c002739cba722740072e9c00d72fcba700080e72e9c0e803975b7
noncomputable def c789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98256659) c789trl c789trr
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18488086109) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x739cbf380e7397e001ce72f7e5c1cbf2ede5d6002c0018000), (unpackWindows 8 3 5 0x22740068897000e011244900020000), c789t⟩
theorem c789tll_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tll.values = true := by
  decide +kernel
theorem c789tlr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tlr.values = true := by
  decide +kernel
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588947405085) c789tll c789tlr (by decide +kernel) c789tll_closed c789tlr_closed
theorem c789trl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trl.values = true := by
  decide +kernel
theorem c789trr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789trr.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98256659) c789trl c789trr (by decide +kernel) c789trl_closed c789trr_closed
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18488086109) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 22056233217
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0c03e0c0cf03c3370c10334c0100c0c300307032
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 424233237
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c0304cc0c0c0073001c0cc00c0c000c3303000cc30c0c
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ccc0cc03e00cfb033e30334c032033070cc133304003e
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 424233257
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x83a42cb00073690b2c5e26da41a82d898e906a04626da41a82d89b6906a046263a41a81789800040cb62600010316438000180000000006010438000180462600010317898e906a0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26820003a1d22c8000e8740000003201c4d00000804045800020100014835c46d89b6904340008da41b61189b6904345e263a410d2d898e904345e26da410d000736906d8
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205156250676) c792tll c792tlr
noncomputable def c792trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b2000038200080001639d6c520da4d72f1483693496c520da4d9a080000e080e5c1b4c4103ad06d310404b0074c41c4d001d31040e58074c41c4d106d310668c520da4d
noncomputable def c792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b41b486303ad06d218f13441b4863c4d001d204c0458074813039706d218e68c520d9d272f14836749cbc00039d2001cda416da68c00039d225b0000e749d6c520d9d2
noncomputable def c792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894319542) c792trl c792trr
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86038329) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x106d003a36901d2148340018000), (unpackWindows 17 3 5 0x3ad825b0e5e268c01d6012d6c4d789a313001c072c045e26822c934100020000), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205156250676) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792trl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trl.values = true := by
  decide +kernel
theorem c792trr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792trr.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894319542) c792trl c792trr (by decide +kernel) c792trl_closed c792trr_closed
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86038329) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 424233277
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11af8003ae026bf8736b817cbe1cd454e5d0dc4b4b17cb800345426be000eb800020f12d2ce5d03c4b4b0000570e8900000000060164380001805f2f5c39a800023712d2c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22f987371750be61cdc5dba163ae38e4045b6b8e39ba16dae38e48b20003c1d42c8000f074000000320101160000806e858000201000187448040458eb8e39
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1215444081376) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba3401e3f2804d39b8fcae5d15c396d8002570e5c6013401e3f290b200003820008000163ae8d39b5c7dba3401d71f404d39b5c7d22c80000e0b974000058e
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116e6e25cee85b9b8973e5d03ae1dac00236b876be5d0dae1dac0458078913ba1601e244c8be39b5be222f801d6f890be0075be242f8e6d6f880020eb876b
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3199005855690) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20670012541) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b5c0eb8737001e1cda8075ae1d87340018000), (unpackWindows 12 3 5 0x42f845f2e8d009a5f2f742c045f2e842c845900020000), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1215444081376) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3199005855690) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20670012541) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 424233297
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1baa801c53c00083b4b0d00083ed2c346eaa00214f1baa80087a800000000601a4380001806eaa0001431baa801c7a8
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83740e3ed540005b8f8418374043ed540005b8f8110020fb71f8004680002010000000c8048d20003b1d
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552454112) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20dd038fada0020fb71afa0dd0003ada8374043eb68002000068e041a87db5c4106f1f6d7123480000e080080edc6be
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd55400039cc106a1f696b041bc7da5ac10c21f6e4b011a01da44f5550000e23013001db92c10c71f6e4b
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3664949281795) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70464793969) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfb7076e001ce3ec87d803b038f021e00200018000), (unpackWindows 8 3 5 0x8374dd54008020d011a46900020000), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552454112) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3664949281795) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70464793969) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 424233337
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc33ff0cfcc330f0cf3c03c30cf0c33030000c03030030c33330
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cccccf30cf0ccfc3330cccf030c30ccc0300c0c33033330c
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcd300c8c0cd33334c3cd0fc0400c10c0043c010cc0400cd
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c003e030f80303333c8c3f230cc8cf32303c8cff2
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 2) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 2) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 424233357
noncomputable def c796tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc33ff0cc3c03f30cfcc33cf00ccc03c30cf0c33030000c03030030c33330
noncomputable def c796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c010cc040001ccf333fcc0c0073f0ccc3333c0ccc0300c0cccc333ccc
noncomputable def c796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c796tll c796tlr
noncomputable def c796trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c80c3233f34cccd30f34003230334cf0d00334cc0d00304c00d30c340ccd
noncomputable def c796trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c03030f8300300c0cc3f233fc8c0f230cc8cf32333c8003e
noncomputable def c796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c796trl c796trr
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c796t⟩
theorem c796tll_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tll.values = true := by
  decide +kernel
theorem c796tlr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tlr.values = true := by
  decide +kernel
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c796tll c796tlr (by decide +kernel) c796tll_closed c796tlr_closed
theorem c796trl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trl.values = true := by
  decide +kernel
theorem c796trr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796trr.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c796trl c796trr (by decide +kernel) c796trl_closed c796trr_closed
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 424233397
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41832012248000dc75345ba6e9b0011200008040000003201000837320900024dcc8240000000060124380001800000c830601345806e9b0
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112e9b994c89a4dcc5c2011201b984c000399061300080001238002320c48e2269374dcb4044b990a3122480000e0889a0dcc5c2
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591109371693) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26e98dd37320e9b8037320c9b9837300018000), (unpackWindows 5 3 5 0x1134011244900020000), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591109371693) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 424233457
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc073301cf0f030013c004cc3cf30f3303c000c33030030f03c3c
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333033cc0fc0f2000f83303300cbc03200304c0cdf0334c0f2
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 424233497
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330330334c032000f83001000c33030030f000c1
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 424233557
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc33330000c33030cf0c33f30
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3001cf3f333fccfff33f3c030f33c3ccccf330fc
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3230f34cfcd300c8c0cd0cc043f0100304cccd
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03000f80c3e0cc0cc3f233cc8c0f2333c8cff2
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 488233217
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2248000dc740020dca8250000000c80400035ca2010000a828804049b5ad6b801263729b00049b94d6b80000000060124380001800126a6b5ae00448000201
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35ae5130000e54144c00239509aa011201b944c00029ae5130008000123800229ae9aa0008a6b5d3400235ad74d22480000e0800235ae9aa
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596957005) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ca835ae535c01b9ad6a9ad729a37280018000), (unpackWindows 4 3 5 0x11244900020000), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596957005) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 552233237
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043301ccc0400c1cc0303001000c0c030cc0c33001
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303030f8cc3e0cc0c003e30334c032303c8c03e
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 552233277
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33303330f83303000f8c032303c80c3e003043301ccc07300c000c330300c004c0cd
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 552233337
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c333f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf333fcccfc3330cccf330c30cccc30cc0c30033300ccf030cf0c
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c80c3233334c3cd33f3400cd303343f010f0043301003040ccd
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c003e030f80303333c8c3f230cc8cf32303c8cff2
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 552233357
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c3303000f8c032303c80c3e30034330100307300c000c330300c004c0cd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 552233377
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3043301ccc043001000c33030cc0333001
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0ccc3e0cc0cc03e300c8c0f2000f80c3e
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 552233457
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334c0323cc0400c130334f0010cc07303c000c330300c0073301
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333033cc0c3c3ecf0f83303030f8cc3e303cbc0f2000fbcc3e
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 552233497
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c8c0cd3cc0400c1f0334f0010cc07303c000c330300c0073301
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333033cc0cf0030f0fb3c3e0cc0c0c3e330f8303ef03c8003ecc0fbcc3e
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 552233537
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf03ff0cc0f03f30000c330300ccc033f0
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff333fc33ff33cfc303f330fc333f0c3fc
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c80fcd300c8c0cd0cc043f01003040ccd
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c03030cc0c003e333c8c3f233fc80c3e
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 552233557
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f83303300c8c0f2000f8330100307303c000c330300c004c0cd
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1896233217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330400c1c030430c1c0cc03001000c3303000cc33001
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0f3303c3303ccc0c0c0f300f8033e30334c032000fb033e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4456233217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058e22c8000e074049006f85522c80000e08045800020100000000601643800018024aa000df000000003201
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x837c2d2c0003e16613000838324bc00042cc4030000842100c00031084030001662100c0458070613
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19596249778) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f0b0df000e001be1665988621084200018000), (unpackWindows 5 3 5 0x92011645900020000), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19596249778) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 8296233217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x448e0cb490112f832d24000324b2010112000080400000032012248000e07536a806f7c04daa37bdf0000041925900000000060124380001804daa000df0136abdef7c0
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x448df065b0112f7c196c0020e0c927226cf7c2ac804480706130008f83249c00241924ae226c01c2ac88920000382226c37be15489b3def8550008000123889b0df0ab2
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591363766357) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x10649ef80df000e0f7bc6f7806f7c1838300018000), (unpackWindows 5 3 5 0x1136011244900020000), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591363766357) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 9576233217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19585617400041d261122c8000e0740060e1585d032f0ac2ae00458000201000000006016438000180032e01c2ae00000003201
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10ac1ccc000560e403011601c1c4c0020e0e92f0000842100c0003908403000800016380060e0ebca0019583af2800041c8403
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597537325954) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1585470ac2b000e1583870741c8721084200018000), (unpackWindows 5 3 5 0xc011645900020000), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597537325954) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 10856233217
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8383a4bc0003ab0403011601c1c4c000410840300010749a4800021084030001582100c8b2000038222c8000e07400041d5835011600008040000000180590e00006000068e0eac80000000c804002000058e
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41d5756001c07075608821084200018000), (unpackWindows 4 3 5 0x11645900020000), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 21096233217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1123732514044b9929450000c8ac8040004a2b2012248000dc740004a515900112000080400039915900000000060124380001800000c9456400000003201
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x232528a70009294a29c044806e6130008373229c00239928a70008e6452b800232514ae0113294a5148920000382000800012380024a514ae
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18440595781) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2529325273252945928b99100dc37300018000), (unpackWindows 4 3 5 0x11244900020000), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18440595781) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 2024233217
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdcf04c0dc304c0103043c13fc3cf00fc00f000c0c3033c3ff0
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3ccc333cccc00f03fb03200fb3cd33343cd3f343fe
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 3304233217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd0f040c1c304c0d0004ff0ffc0cf000c0c30f3c0c01
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f003f3333ccf00f0ff803e03f8032cf34fcdc0c8333
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 9704233217
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30430010300433f0000c330303c3c03ff0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c333303ccc0f320cf340fcd300c8003e
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 10984233217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300100304fcf00cfc03ff00c3c0f0f0000c330300fcc03cf0
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3303c3c003e00ccc333303f34c0320333403cd0cf340c32
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 16104233217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd3f070c13304c0d3004ff0ffc0cf000c0c30f3c00c1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff3333ccf03fcffb03ec3fb032cf34fcd00f8333
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 21224233217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44806fa35011237d2d340005a6b2010000000c804000526b2012248000e0740005ad3590225a000df000003e9359000000000601243800018000014b4d6400448000201
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94b5a69c0025ad69a7011201c1a4c0020df49a70008fa5a69c0023e934ae00094b4d2b8892000038201134b5ad34044dad6b4d000800012380025ad34ae
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18453457741) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b52d67d2c37d2d69d2d37d2601bc0018000), (unpackWindows 4 3 5 0x11244900020000), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18453457741) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 22504233217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf07300dcf3040cc10f30433c10c307300100304f0f0000c330300c00730c1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33cff3333303f83333300fcc03e03cf8c0320cf3733cd000f8cf3e
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 808233217
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf03ec0c803e0ccc0cd3307cc1030403030c0c01c3070cd
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 872233237
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370c13307cc1f030c0100c303030c00c1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc03ec0c8cf2f3cb03e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 872233257
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c1033700100c0c30f030c01
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc03ec0c8cf2f3c8333
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 872233277
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccc03e33cbcf20ccf0cdc3040cd300403030c3c0c0307032
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 872233337
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e0ccccc03200304c0cd3c3c8f00cfc030000c000c330300c0303001
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 872233377
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10334c0100c0c30f033c01
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc3e33cbcf200fbc3e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 872233457
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340c1c304c0100c0c30f0f3c01
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc03ec0c8cf2f3c8333
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 2216233217
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cd30040c100c303030c30c1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf33300fb03e0cccf33
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 3496233217
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc334c0100c0c30c0040c1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3300f8333cccff33
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 4776233217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fccf03203370cd030403030c0c01c30403e
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 9896233217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203370cd303400dc037c0d0304c01f00400100c0c30c0070c1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff3cff3333cc00fcccfc330ccf03300f803330ccf33
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 11176233217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040cdc337c0100c0c3030040c1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf33330fbc3e0cccf33
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 16296233217
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030040c1
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf3300f8333cccff33
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 22696233217
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc10c30730c1033073001000c330300c00400c1
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd333343ccdcf334f0cd3033430cdcc3340ccd
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f30cccf33330c3ccc33e000f8c03e00cf80333
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfc033f3f3ccf03ffc0fcc33f
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1064233277
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c10c0073001003070ccc000c3303003330cccc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf033e0ccccc03e30334c032000f8033e
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1064233337
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ab367d1b0000236cfa245660db3e8912acc9f46c0000167d1a400020e4fa24000000006012438000180000127d1a415980e4fa24
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x44b6cf5514ab2000e1240448e4f551cc12393d544892000391dcc12000080400000032010000fa34806092000391d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829249) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159849f44b600080001239598000048e000927d12d889200003824ab2fa361648953e8db658254fa36d960920000382
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3304d1b67ab011201c9e4f3048072793011346d9eac89551b6cbe566167d12d88950072cbe825401cb2fa09551b6cbe
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631194806) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3505958745425) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x51b6b3e927d003936cf1c9efa340018000), (unpackWindows 10 3 5 0x12acab30825444ab3048089824844900020000), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829249) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631194806) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3505958745425) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1064233477
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c30430013f3f3fcfccc007ccfc0f3f00cfc000c33030333f33cfc
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333fcccc33333ccfbf33eccccfc03e0ccf8c03230337c0cd000fb333e
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1128233217
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30730c1033043cc1cc00400c1000c330300c00430c1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccccc33e00ccc3333000f8c03e03334cccd300c8033e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 2472233217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc37330dc330430c103304ccc1003043001cc0040330000c33030c0cc300c1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c0f3303f3333333f833330303f033e033f8c03e300c8003e00cfb0cfe
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
