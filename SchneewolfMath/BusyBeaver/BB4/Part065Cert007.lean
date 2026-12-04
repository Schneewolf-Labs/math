import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c773M : Machine 4 := unpackMachine4 18489493207
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30fc03fc0cc3f30f8c323cc803100003000334f3e
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 18627093547
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d00337f33c000c40c310c0f3f03c00003f00000c00333c
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fcfcf30c0fc333f0ccc8f03303334fccd0c0c8f0f3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 18630309207
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c0df0340310003000f000c31
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc330038c0ef038c3f
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18633509207
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff03b00e303bc3330c8c0df0340310003c00c0c400e
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18639909207
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00ff0c038c0333c0ccc00d3c037f000000033000000c43032
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 18665509207
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323037c0d30c8c310003c0000c7c31
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef0cfc3f
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 18668709207
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0fbc33f0fc03e30cbc323034000f000031f034c3e
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 18671909207
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03fcc3330fbc3ef0cfc0d30c80310003c00303403e
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 18687909207
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f8f0330c0fcf00d00003f000000c43032
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 18627173447
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff0f4c32f0cfcfc00c40fc0003c0033f0c3d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 18633581207
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc0f4ff1ffc4c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffff3bcce3f3bc33f03bffd30cb3fdf3f43fd3ff4cce
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 18639981207
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70310003c0000c43f1
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdf0f40fdc3f7cfd
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0ccfce30c8ccef33bfce
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 18665581207
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f10003c0000c4c3d
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fccfe3ff7ffd30c8ffe
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 18668781207
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcffefff8cfef0cbc3ef3fbc33
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 18671981207
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f03ffcff3ffbc33fff4c3233f8c3f
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 18687981207
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33f8ffef0cc0ff
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 18633589207
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c338f0f20c0c830f2fc3cbc03d3c0f4003100003f000300f7f03d
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffff03f003fc303f3c0cff0333c0fc30ff
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 18639989207
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cef0f4c32033b0310003c0000c4c3d
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc03ff338c33f0cf03f
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 18665589207
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbcfef0cfc3d30c80310003c0030f40fe
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 18668789207
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc3230f8c3d0003c0000c7c3d
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33fbcfef0cfc3f
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 18671989207
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f03ffc3333fbcfe30ffc3d30c80310003c0030f40fe
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 18687989207
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc30fe3c3fbf0fe3c0f7f03d00003f000000c43032
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0ff3c0fff03f003fff0ff
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 18627197207
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03ffc3d30c80310003c0030f7c33
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 18947109247
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330ff00d0000ccc00c4c32
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 18947189247
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8c3233c80310000cccf33303d
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 18959845267
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3233c8f310cc7331fcc7ccc00c70c000000c03333031
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffc33c03803330ff0ff
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 18972645267
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc320000ccc00c700e
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 18975845267
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c8ccc00000c00333ccc
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fc0ff33ffc33c03803330ccc3f
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 19004645267
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8cf2f3c80310000cccf330c32
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 19007845267
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fec0f80fe33c833130c8ff2ff303cc3f30ccc00003c0f330031
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcffffcc3f33fcccf3cffbc33f3ccc3f
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 18947045327
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3cc803130c8ccc000030c3f33c33
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 18950245367
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23cc7f3130cbccc00c70c000000c03330331
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3c3bf0ef0cc0ff
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 18953445367
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc330c3b30e30fc0f130c80310000cccc0c4c0e
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 18956645367
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f33fcc00c7ccc00003c033303cc
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0fcb3f23fcb0f20cc8f3203c8cf2
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fccff3ffcc0f3fc3bc33fccfcf3
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 18966245367
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f0c38c323cc8fcc0000ccc00c7c33
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 18969445367
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f0c38c323cc8fcc0000ccc00c7c33
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 18972645367
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fcc00c7ccc00003c03330fcc
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038ff230c8f3233c800e
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c809tll c809tlr
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3f03cff0ef0cff33f3ccf3f
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 18975845367
noncomputable def c810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff300cc00000c00f00ccc
noncomputable def c810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38cf230c83323cc8ff2
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c810tll c810tlr
noncomputable def c810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3cfff300fff3330cfc333ccc0f3
noncomputable def c810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tll.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tlr.values = true := by
  decide +kernel
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trl.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810trr.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 18985445367
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233c7cf130c80310000cccf333c31
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc330cf8f3efcf8c3f
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 18988645367
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e33cbcf20cf80310000cccf330c32
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 18991845367
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4fccff33ccc00003c033303cc
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8cf230c83323cc8ff2
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c813tll c813tlr
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ff3cff3303cccf33fccf3f
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 18998245367
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8cf23fc83320cc4c323ccbfccf330fcc033000003003c03330031
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3f03cff3ef0cff33f3ccf3f
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 19004645367
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff300310cc7ccc00003c03330fcc
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8ff203c8cf20fc833e
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3cc3f3ffcfc330ff8ffefffbf33
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 19007845367
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e33c8c323cc8ff200c4fccff30ccc00003c0f330331
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 18947045387
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333fcbc333cc833130c8cf2ff303cc3f30ccc00000c0f330031
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18972645467
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2003803230c8cf2f3f003100003c033f0331
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff03bc3303cc0ff
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 19004645467
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f8ff233c83f2f0f80310cc4cfc00003c0f3f0c32
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc333ffbffe0fcc0ff
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 18947045527
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3fcbc3330fccff
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 18947061547
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32f0ccc3f00340cd0000cfc00c43cd
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 18947077547
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3cd0000cfc00c4c32
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 18947093547
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff330c80310f34cfc00003003ff0f32
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 18947101547
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340310cc4ffc0000cfcf3f3ffc
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff37f0df03430d3c343cd
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c824tll c824tlr
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccccf23fcbc33f3ccf3f
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 18947133547
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3fd0000cfc00c4c32
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 18947141547
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000cfcf3f3c31
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc33fff4c32f0c8c3f
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 18947157547
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fffff43fd3ff7cfc0000cfc00c4c32
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 18947197547
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233c83fd3ff7ffdf3f003100003c033f0331
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 18950245567
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8ff230c80310cc4cf20ff0cfcf3f00fc00003c0c3f33fc
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fffce0f38fcef0cfc3f
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 18956645567
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf31c3cc4cf31c00c7f0fc000c40f31cc3f3c3c00c3f303c00000003c030f00f0fc
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0338c0cec003bf3f20003800ceccfc830320cfcbff31cfcc4ff31000c8f3f2
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0c0fff03f003ccf033fc0cf00f33cf3833ceccf38c3ce00f3b03cef0f3bf3ce
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0fffccffff3fff3fff03ffcf3fffcffc33ff3c3fff0ffccfff0fff
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 18959845567
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc320000cfc00c43ce
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 18966245567
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff33cc803130c8cfc00003003ff03ce
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 18972645567
noncomputable def c833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32fff00310cc7cfc00003c033f0ffc
noncomputable def c833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c38ff20cc8f3233c800e
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c833tll c833tlr
noncomputable def c833trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cfcf3ffcfc330f38fceff3bf33
noncomputable def c833trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tll.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tlr.values = true := by
  decide +kernel
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trl.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833trr.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 18975845567
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00000c00f03cfc
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f383f230c8f3233c8ff2
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcfff330ffcf30ccff3333cc3f3
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 18982245567
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc320000cfc00c43fe
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 18988645567
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfef0cbc3e33f80310000cfcf3f0c32
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f3ffbffef0cfc3f
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 18991845567
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff3ff8c320ffbcfc0000cfc00c7ffe
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 18998245567
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc8c3200c433133c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc333ffbffe0fcc0ff
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 19004645567
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20ff8c3233c83f2f3f003100003c033f0331
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ffffbc330fcc0ff
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 19007845567
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff8c3233c8ff2f3f003100003c033f0331
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 18947045587
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcc32f0cfcfc0000cfc00c7c3f
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 19011053367
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcccd000300c00c4c32
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 19011053567
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8c3233c8ccd000303c00c7ccd
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 19014309207
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23337ccd30c83313cc70c000000c000c7f31
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3c3bf0ef0cc0ff
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 19030309207
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f0c38c323cc8ccd00000313f37c33
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 19014317207
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31c3033c00003000cc00031
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323cc8fcd3337ccd0f37fcd
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0cc333ffc8c0e3c3bf33
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3ff0fc33f3cfc0ff
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 19046317207
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf323f34c323334f0d03343cd03c7fc000c7f000003c00f300c0d
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fcff3ffccc3f33ccf33fccfc333cf8c330ccfcf3
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 19030389207
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff33cc8ffd30c8031000030033f43ce
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 19011197207
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcc32f0cccfd0000031f3f7c3f
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 19081493207
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccef0ccc3f003700d0000c0000c4c32
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 19094245227
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf20cc4f31fcc4f0cfc330c000000c00c30031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f333bccef0cc0ff
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 19094245247
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc0e333bc3300c40f1000000c0c30c32
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 19094245267
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcccef0cc3f330c80f2000030c00c43f2
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 19094245287
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffc3303cc3f330c83f2000030c00c4cce
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 19094245327
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3f38f323338031000030c30cbc33
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 19094245347
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3f38f323338031000030c30cbc33
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 19094245367
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3cc83f23338032000030c00c4c32
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3fccc0f3f3cfff3
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 19094245387
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce03c83f23338c32000030c00c4f32
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3f0cff33f3cfff3
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 19094245447
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4031f0c4cf10cf0f3c0000c3cf0f3f3c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccfff33bc33f0cbc0e3338c3f
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 19094245467
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30c8cf2f3cbf3c000033c3cf0031
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 19094245487
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3cc8cce0f3803100003000cf0c32
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcff3fccccf3f3cfff3
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 19094245527
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00000c00f00f3c
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8f3233c83313ff3ffc00c4c32
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcfc33f338fceff3bf33
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 19094245547
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e30c8f323038031000003c0cf00f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cffcf33f3bc33fccfff3
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 19094245567
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380f20fc8c32000033c00c4f32
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3f0cff33f3cfff3
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 19094245587
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383f23338c32000033c00c4f32
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3fccc0f3f3cfff3
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 19097493207
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ffffcff33f3ccc3f3f38f32333830d000003130cbc33
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 19110245327
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0ccc3ff030031000000c3030c32
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 19110245527
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2fff00310cc7cfc0ff3c3c00003c033f0ffc
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33fbcfef0cc0ff
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 19126245227
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0ccc3f0f30031000000c0330c32
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 19126245287
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc3200003cc00c4cfe
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 19126245327
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff333f8c323cc83cc000030000c4ffe
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 19126245367
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe3cc83f233f8c3200003cc00c4332
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f3fccc0f3f3cfff3
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 19126245387
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe03c83f233f8c3200003cc00c4f32
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3f30ccff33f3cfff3
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 19126245467
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc3200003fc00c4cfe
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 19126245487
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff33f803130c8ffc00003fcfff3cfe
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 19126245527
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc833130c8cf23ff3ffc00003c00ff0031
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3fbc3330fccff
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 19126245547
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffef0ccc3f0fc4c3200003fc00c4cfe
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 19126245567
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3f30c83f200003fc00c4cfe
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 19126245587
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3f30c83f200003fc00c4cfe
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 19129493207
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff333f8c323cc803100003000f34ffe
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 21766245227
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fccceffc4c32f3383f1cfc4031000300cc0c4ff1
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 21766245247
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fccceffc4c32f3383f1cfc4031000300cc0c4ff1
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 21830245267
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4031000000cc033031
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce00c8c3233380c3
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 21958245267
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000300c00c43f1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303ffcce30c800e33380c3
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 22278245267
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccb00320c0c8333233c30003100000c00c30c3003f1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fcc3c333f0c00ff0c3383ccec33cb03f2c3fc8c0c3
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 22470245267
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f030031000300c3033031
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fccf3f3cc0fff3380f3c0c8c32333b0f3
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 22854245267
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0f303ffcce30c8cce03cfff1cfc4ff1c0c4000c0300310fc4032
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 22918245267
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x168b8add1005a00eb74493a4b8add128e92e2b74401680001c924e900eb744000000004024e9000071ca3a40001c728e900eb744
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x749d15c64b8b47000792e749c75c64b8b471d7192e2d1c0000e08002800048a000004b4a040002e2d281749c0000e09d27000792e
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25a5cb472e2b8ca000a03ae348002ae2b8d2749c03ae328b4700eb8ca000a00268d80029d71a36000b15c68d9d272e2b8ca
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16915c56ec05a1d715bb93a515c56ee8e945715bb0168001d6ee4e91d715bb000115c5a5e4e900075bba3a4001d6ee8e91d715bb
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30873239) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775045978414) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x2d28e949d22d1ce9380028000), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30873239) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775045978414) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 22982245267
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16cb8ae51005b00eb944a4a8b8ae512d2a2e2b944016c0001c9292a00eb9440000000040292a000071cb4a80001c72d2a00eb944
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x952515c68b8b690007a2e952475c68b8b691d71a2e2d9c0000e08002800048a000004b4a040002e2d281951c0000e0a5490007a2e
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4a875c572e92a00075bbb4a8001d6ec05b00075bb00000025a5c0001d71697000a0026cd80029d71b36000b15c6cd80004571697
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab8ae36e5492e2b8d32da4b8ae34c00280eb8db016d15c572e54900eb8d3016c75c572e92a45715cbb4a915c572cb6900eb8d3
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103681615307) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784172784174) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x2dad2a52542da52a480028000), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103681615307) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784172784174) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 21830245287
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c3233380033fc43f1cfc4031000300cc0c7ff1
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 21894245287
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c3233380033fc43f1cfc4031000300cc0c7ff1
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 21958245287
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cfc4ff1ffc7031000300c00c43f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0c303fc0030038ccef3380c3
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 22022245287
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c3233380033fc43f1cfc4031000300cc0c7ff1
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 22214245287
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c3233380033fc43f1cfc4031000300cc0c7ff1
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 22598245287
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c3233380333fc43f1cfc4031000300cc0c7ff1
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 22662245287
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303fc033333bcce30cfff1cfc4ff1c0c4000c0300310fc4c32
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 22918245287
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc00ff0c3380fcec00cc03f10c0c803cc00000c00c000c4c0f2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 22982245287
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36af2819cf403b6d500000002281000004bca0405d00edb54000000004034bd0000b1c01740002090b3d00edb54
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29db5d3e9ce6dabe7a4002800048a000a00274f8059b6af9e92cf403e576673d00f95d9000adabe7a4b39b6af9e9
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24965518809) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d1db57af5eac0000e0c0000009797000076d5e5e7a58007d662ce676d74fa7399db5d3e2e96001f598ba80000383
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9e9603b6bac00280edaeb2e9603b6bac05d00076c39cf476d5ebcbab0007cb79eac001f2df4bd00076db
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772319958959) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24056126782) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db501da00240038000), (unpackWindows 11 3 5 0x139e8b3d697a017539ccb3980b39e965d2c0028000), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24965518809) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772319958959) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24056126782) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 21766245367
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8cce00c4000c0303f1
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 21894245387
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff00c0fff338c323338c033fc43f1cfc4031000300cc0c7ff1
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 21958245387
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cfc4ff1ffc7031000300c00c43f1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fcc03c038ccef33bc03
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 22022245387
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7031000300c00c43f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303ff003333bcce000cc03
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 22150245387
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccce000cc0300c43f1000000cc030c32
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 22278245387
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0038cce300c3f1000300c00c4c32
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 22662245387
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3338c33f0cc3f1000300c00c4c32
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 22790245387
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73cc00c4331cc300cc00000c0c0330cc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3333ccc0ff3338fce3cc8cf23fc8c33
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 22918245387
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3cc00c43f10c3330c000000cc0330cc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc333ccc3f33338fce03c83f20338033
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 22982245387
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccce30cc3f1000300c00c4c32
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 21766309427
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3003430320c3380031000033000300f003f1
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 21766269447
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdcfc4ff1ffc703130c703c000003c00c43f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcce03ff0ff033b0ceff34c32f0c8cce
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 21766277447
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373f13fc7ff1c0c4c31000303c00c43f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0c8cce3f37fcd30cbcce
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 21766309447
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f488000281016936aa3322fa4daa8cc2d220000a0405a1daa8cc000000004022fa000089c016800022922fa1daa8cc
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8be803b5515f48aa6d7a9016803b5515f4880ed7a9000004b4a040002a6d2812d2203b5ea4b48aa6d7a9
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa76aa748002b553a36a45ed54e8da9178007a368be8a9b55169128000382000a00012280028009a36
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d22d54dafc00035536972d22d54dafdf488007697000b36aa74a917cdaa9d22d22001da5c0000009697
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823837886930) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24203679045) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6aa6a9b4076cdaa3b5400240038000), (unpackWindows 7 3 5 0x117d005a3e912d2348bc0028000), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823837886930) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24203679045) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21766357447
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff73f13fc7ff1c0c4c31000303c00c43f1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0c8cce3ff7ffd30cbcce
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 21766245467
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fccceffc4c32f3383f1cfc4031000303cc0c4ff1
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 21894245487
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c323338c033fc43f1cfc4031000303cc0c7ff1
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 21958245487
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cfc4ff1ffc7031000303c00c43f1
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffcc303fcc03c038ccef338cc3
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 22022245487
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0303fc003333bccec00fff1cfc4ff1c0c4000c0f00310fc4c32
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 22150245487
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff300c0ff333bff130cbccecfc70310fc703c000003c00c4ff1
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 22278245487
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0303fccce003b00ef33bff1cfc4ff1c0c4000c0f00310fc4c32
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 22662245487
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff0cc0fff338c323338c333fc43f1cfc4031000303cc0c7ff1
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 22918245487
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4031000003cc0f3031
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fccce30c80cec33bcce
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 22982245487
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff338c323338c333fc43f1cfc4031000303cc0c7ff1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21766309547
noncomputable def c923tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x214801eb64bd2007ad92f587666508566dd9942f59b766501500003472578000d1c0000000802148000200bd20000802158766650
noncomputable def c923tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x21406f49d6eb740081d99b00021b766c085265badd2f4996eb7416c1d98db2579b7636c16c6dd8db2149d6eb74
noncomputable def c923tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160934814572) c923tlll c923tllr
noncomputable def c923tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x25bdbae549161666a5645847ae54996f1eb9524585bae54900500d850458400a5490006dd1404001998f210007663c865bc00a549
noncomputable def c923tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x56ddc216195d8ef79be5763bde4014767085be500dbde619598ef79161766a5665bdd9a95986500dbde6f9598ef79
noncomputable def c923tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 162094754137) c923tlrl c923tlrr
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 7521537) c923tll c923tlr
noncomputable def c923trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1dc081600500740ba19400070abe50001c280019c08168656dd52f6f95b754bd00576386c61947654bdbe51d952f401400070a
noncomputable def c923trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x1617545a5a5bdb7528e1616545a5a5bd9516961611d94a3a5bc76528e96f00048d801596ec7600575bb1d8585b7528e
noncomputable def c923trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23689433654) c923trll c923trlr
noncomputable def c923trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe565b7aba19401deaebe50077aba19596deae00f6dd6e6a1a5b75b9a00f1d96e6a1a4765b9abe91d96e6afa5b75b9a
noncomputable def c923trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x96f75b769c58596dda796f65b769c585d6dda700075b74fc58401d997be575b7ab800001cb1700065b74fe5bc01d997
noncomputable def c923trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144247807662) c923trrl c923trrr
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 162098648726) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 362340785) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6dd75b65b1d9007000), (unpackWindows 6 2 6 0x96fbe5865161005000), c923t⟩
theorem c923tlll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlll.values = true := by
  decide +kernel
theorem c923tllr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tllr.values = true := by
  decide +kernel
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160934814572) c923tlll c923tllr (by decide +kernel) c923tlll_closed c923tllr_closed
theorem c923tlrl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlrl.values = true := by
  decide +kernel
theorem c923tlrr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlrr.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 162094754137) c923tlrl c923tlrr (by decide +kernel) c923tlrl_closed c923tlrr_closed
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 7521537) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trll.values = true := by
  decide +kernel
theorem c923trlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trlr.values = true := by
  decide +kernel
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23689433654) c923trll c923trlr (by decide +kernel) c923trll_closed c923trlr_closed
theorem c923trrl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trrl.values = true := by
  decide +kernel
theorem c923trrr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trrr.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144247807662) c923trrl c923trrr (by decide +kernel) c923trrl_closed c923trrr_closed
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 162098648726) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 362340785) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 21766389547
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc403fc30ff3c3fcf00f0c0fc00003c000300f3c0fc
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc4f3f1fcfc40ff1fc3c403f1fc0c430f13c3c433f1
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338f00efc03830cefcff43032fffc433fd3cff7f032
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ffffce003fcf0ff03f383fce0cf38f3cefcf38ffce
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 21766397547
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x53074df9414c4537e5195134614c654007853235001e14c8d44d18531b58000b1c6d61d37d12338000200000000080193800020014c0002c71b5914df44
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x236c02e35965b4df8d65b8d185b516e31e16d44565185b5165b00b8d64564009d396e300274e401402d9310001c914040025245010054df64c4564785b51
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 34049) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x564000e2e6e300038b801401cc2665d0001c2a37400070a0054e5309996d14d18d8db453463596c74d18d0051d3959401514e5658db1d3463401400070a
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x56401d3776e30074ddc56534536f000007245c0013949176e34d14dbe36c01d68665b4d15a19b8d14d47e6e31d351f856514d47e65b0075a1a36d345686
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23160214654) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152156234585) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x4e54531d34d1007000), (unpackWindows 6 2 6 0x6e38db65b159005000), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 34049) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23160214654) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152156234585) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 21766245567
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccce33c8ff23f380310fc70fc000303ccff0c32
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 21830245587
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccce330c3f1000303c00c4c32
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 21958245587
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffcc303ffccec038cce330fff1cfc4ff1c0c4000c0f00310fc4c32
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 22150245587
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc303fccce30c8f32030f33c00c703c00003000cf03f1
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 22278245587
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff00310cc703c00000c00f030fc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff330cfc303fccce33c8ff20c38fce
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 22790245587
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff00310cc70fc00003c0c0f03fc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccff303fcfce33c8ff23338cf3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22918245587
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc73fc00c70fc000303c03f03fc
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f33fccfce0fc8cce0f38cf3
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 22982245587
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf33338fce3fcc0310fc70fc000303ccff0c32
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21769453207
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcccec034c32f33b3f13fc703100000310fc7ff1
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
