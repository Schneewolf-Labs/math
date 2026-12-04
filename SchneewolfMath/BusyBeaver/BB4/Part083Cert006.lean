import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c771M : Machine 4 := unpackMachine4 7916647327
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03cbc32fccbcf2fc3030c3c30c0c000000cf030031
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83c3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 7916647347
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8fcf23ccc8ff32003c80c313c0c80f0c00000030c000c4fc32
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf00f0c30cf0f33c3f3e003f83c3e3ffc8303e0ccf80cfe
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 7916647367
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c403230c8f0c00003000c33f0c
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf2fcc80f233c8ff2
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 7916647387
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c8f0cfc300313033c0c0000300003030c
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e03c8cf20cc8f32fccbcf2
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03c0cf0f0c00f303cccf
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 7916647447
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0c80f2fcf0031000033c3cf0cf1
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff83c3333c3fe03f8cfef3f8ffe
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 7916647467
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3c80f233c8ff2f0cbf3c00c433c00003003cf3f32
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3c3333c3cf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 7916647527
noncomputable def c777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00000c00f00f3c
noncomputable def c777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fcc80310ff0ffcfff0331
noncomputable def c777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c777tll c777tlr
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3c3c33ffbffe333fcfe03f8cfe3cfbff230fbc3efcf83fe
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777tll_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tll.values = true := by
  decide +kernel
theorem c777tlr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tlr.values = true := by
  decide +kernel
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c777tll c777tlr (by decide +kernel) c777tll_closed c777tlr_closed
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 7916647567
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03cbcf2ffc8031f0c8f3c000033cfcf3f32
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0f0cccff33c3fe3ff8cfefcf80fef3fbffe
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 7916647587
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803130c8f3c00003000cf3f3c
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf2fcc80f233c8ff2
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 9196695207
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8fcf23ccc8ff32003c80f0d3c0c80031000000c0000c34fc32
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf00f0c30cf0f33c3f3e003f83c3e3ffc8303e0ccf80cfe
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 9196775207
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf23f3c8f032003c8f0f200cc4033d000000cc0000c40f3d
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03c30c33c33cf0fcf800fe3ffc8303e0ccf80cfe
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 14316647287
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cb00320c0c8003100000300c3c0330031
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fb303e003fb003ec03c8c0f2f03c8303e
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c782tll c782tlr
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3ff00ff0c3fcf3c30cf0f33c3003fcc3c300f0f03c33030fc0fe3000fc003f030fc3c3
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0xfcc3f0cc00), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 14316647327
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333fc0f230f80fef030031000000c3033c32
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 14316647447
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f80fe33f83c330fbc3203c80310003c3cf0c7c3e
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 14316647487
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ecc0c8f032003c8003100003303c3c0f3c032
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff00f0fc0ff0c3fcf0c3003f8f003fc00ff0c3
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 2) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 2) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 14316647527
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc80f20cc7ffc00c7c320ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff0f0cffefff8cfff3f80fe33f8f3e30fbc3efcf83fe
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 15596655207
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3c333fccfef0f80fef3f80f2f037c3230c4000c000031f0c4c3e
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 15596735207
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30f80fe0f0fc3df0c80310003c0030f40f2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 20716647227
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333fc0f230f80fe0f30031000000c0333c32
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 20716647267
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe0f0fc3200003cc00c40f2
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 20716647287
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf23cfc80f313c0c800f200f300fcc0000003c003f000031
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc30ff033fc03ff033f803c30c0f83f3e003f800ff
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 20716647327
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbf3203c80313f33fccf0cbf0c0c30f0c30300000c0000cf0303cc
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff0f0cffefff8cfff3f80fe33f8f3e30fbc3efcf83fe
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 20716647347
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c8f032003c800310000003cc03f300f31
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc03c30c3fc00fe3ffc8303e0fcf80cfe
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 20716647367
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c433130c8fcc00003c00f33fcc
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf23ccbf3203cbcf2
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff030c3c303ffcff
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 20716647387
noncomputable def c795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00000c00333ccc
noncomputable def c795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f2ffc80f20cc7c32fccbcf2
noncomputable def c795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c795tll c795tlr
noncomputable def c795trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe3cfbf3e03fbcfe
noncomputable def c795trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f0f0c33f3cfccff
noncomputable def c795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c795trl c795trr
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795tll_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tll.values = true := by
  decide +kernel
theorem c795tlr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tlr.values = true := by
  decide +kernel
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c795tll c795tlr (by decide +kernel) c795tll_closed c795tlr_closed
theorem c795trl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trl.values = true := by
  decide +kernel
theorem c795trr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795trr.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c795trl c795trr (by decide +kernel) c795trl_closed c795trr_closed
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 20716647467
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0f0ccff33fbc3e03fbcfe03c8031f0c8ffc00003fcfff0c3e
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 20716647487
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe0f0fc3200003fc00c40f2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 20716647527
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f2f0cbf32f3cbffc00c43fc00003c03ff0331
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffff83c3f3ffcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 20716647567
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c80f20fcbffc00003fc3ff0031
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83c333fc3fe03f8cfef3f8ffe
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 20716647587
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3ef3cbf3203cbff20cc7ffc00c43fc00003c03ff3c32
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0f0ccff0ffc3fe3ff8cfefcf80fef3fbffe
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 21996695207
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8f0323f0c8ff32030c403cd000000f00000c40fcd
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03c30c3fc3cff0fcf800fe3ffc8303e0f0f80cfe
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 2) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 21996775207
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf203ff4f032003c80f31000000fc0000c403fd
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc03c30c3fc00fe3ffc8303e0fcf80cfe
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 1519847207
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0f0cc31000300000c40f2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 2799895207
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d033400dc3c73f1c034031c0c43000000c003c03331
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cf0f0f0cc0f333cff203f80f20f373cd33c83fe
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 2799975207
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733dcfc7331c3c703dc0c4fc000c4cc000000c00f00331
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf3c3c3c3303cccf03f8cf23fcb3fdc3f43fd03c83fe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 7919847227
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c300c400000300f2
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 7919847247
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c300c400000300f2
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 7919847327
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c300c400000300f2
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 7919847347
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c300c400000300f2
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 7919847367
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f30c300f0c00c30c00f30030c30cc03e003c8003e000c80000000300031300c800fe
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 7919847387
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f800f2000f8003200000000c000c4c032
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f30c300f0c00c30000c3003cc00c30c3
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 7919847467
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf03f83c3303cc323cc803c000030000c40f2
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 7919847527
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0fe0f0cc0f00c433100000c000f00f2
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 7919847547
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3fe0f0cf0f0fc80f103c833c000003c00c40fe
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 7919847567
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c300c400000f00f2
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 7919847587
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fcc30c03c30030c3003cc00c30c3300f800f2000f8003100000003c300c800fe
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 9199895207
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c3003400000c40f2
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 9199975207
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0fe0f0cc0f0cc403d00000c000c40f2
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 14319855207
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f203f83c300c4c310003000f000c0d
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 14319871207
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c303f0c30c00fecc00f30c3003cb300d300c8003100000f0000c034c03e
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 14319879207
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f800fe303c800f2c03cb003ec00c8300dcc034003100000f000c00c4c032
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff303f0cf0f03c330f0f33c3cc30cc0c30c30c3003303f8c003cc00c03c3
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 14319903207
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c80fe0f0c00d0003c0000c4c0d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 14319911207
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ff30c300f0f3003003f830030c30c003e300c800f20c03400003c0000031cc034c03e
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 14319919207
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f20c037300d000c800310003730000000030003c000c00d
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc303fcc30c03c3000ff30030030c0003300f800fe0c00c30c3
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 14319935207
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0f0cc3d0003c0000c40f2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 14319943207
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfe0f0cc3df0f40310003c00f0c40f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 14319959207
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e300cbc032003c8303d00000f000000c7303d
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcf0c300f0c30c3003fb30033c00f30c3
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fc300), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 14319991207
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0f0cc3d0003c0000c40f2
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 15599847207
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfe0f0cc3f03c80fe0000031f0c4cfe
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 20719847227
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe0f0c031000000c03300f2
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 20719847287
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0f0c03f30fc33103c80cc00000c000c40fe
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 20719847327
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fc031000030003300f2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 20719847347
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fc33100000cc00c40f2
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 20719847367
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0330c03c30c30c00fecc00f30c3300f80332003c800310000000cc300c8033e
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 20719847387
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3030f0c0f200000cc00c40fe
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 20719847527
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3fe0f0cf3f03c80310cc40fc00003c00ff00fe
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 20719847547
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc3f103c83fc00000fc00c43f2
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 20719847567
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc0f20fc83fc00000fc00c40fe
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 20719847587
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f00f2
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 21999895207
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f83c330fc0cd000030000c40f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 21999975207
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3fe0f0cf3f03c80fd0ff403100003c00cc40fe
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1539047247
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0cf00c400000300f2
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1539047267
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c3c3003c032000000c00c40f2
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 1539055427
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f000d
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 1539063427
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f000d
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 1539071427
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0f2030c3c300c400d0000c0000f0032
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 1539079427
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c80030f0c0310000c0000f000d
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 1539095427
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f000d
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 1539103427
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f000d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1539111427
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0f2030c3c300c400d0000c0000f0032
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1539119427
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c80030f0c0310000c0000f000d
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 1539159427
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2f0f40f2c0f703100f4c3dc3f0c3c03f3c000000c0000f0031
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33ffc3033c3cfcf0fc030f0f003f3c8003300cfc3
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 1539175427
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf0cf433100f40f20cf0cc000f0f000000c000300031
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 1539183427
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc40f13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcbffd03c83c30ff4cfdf3f7c3d00f4c3d03f4ffd
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 1539191427
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c0310000c0000f003d
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1539199427
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c30f0c00f00c403d0000c0000f00f2
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1542247447
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0ce0f0cc31000003c00c40f2
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 1548647447
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03380c30f0c03203c8031000003c30c400e
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1551847447
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03383c3003cc31000003c00c40f2
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1558247447
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43331000c43031030c40c3c00cf00f00000000300000f00f3c
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf00f380fce00f0c00f20033833f10c3c43cf10ffc40cce
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1561447447
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c4033103cc430f103cf0003100000003c00cf03031
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf03f3803c30033c00ce0ffc400f2033c803ce
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1564647447
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c43cf100cc400310c0c40f3100cf00fc0000f00cc00000000c000f000f3c
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c0ccf00c3c0cc300f0c0f0f00f380cf2003380f320ffc40332003c80fce
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1567847447
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c303030c3c330c40f2000003c00c40ce
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 1574247447
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033ccfe03c80fef3f803130c4c3c000003cf0f3c31
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 1580647447
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33c00cf0c33cc0fecc0f800fe00f0c00f2cc0c4f032000c40000000f0c03c0c0c4303e
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 1583847447
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fe0f0cc0f00c4c31000300000f00f2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 1590247447
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc400310c0c4003c0000003c003f000f3c
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c03c30033c00fe0ffc400f2033c80ffe
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 1599847447
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0cc31000003c00c40f2
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 1539047467
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c83c300c400000f0c32
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 1539047487
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cb00f2303c8003100000003cc00f30031
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0cf0c00cfc033f03c33000c300300f0cc3c3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 2819055207
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0cf003400000c40f2
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 2819071207
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c3c3003c032000003100340f2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 2819135207
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c83c300c4000300003d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 2838343207
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10ccc43f310c3c43031030c40f00000000300000c43c31
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf00f380fce00f0c00f200338033d000f40c3d03cf40cce
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 2870343207
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40f310cfc400310000003c003f003031
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c03c30033c00fe03cf400f2033c80ffe
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 2819151207
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03c83c300f400000c4c32
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 4102247207
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0cf03c800000c400e
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 4105447207
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0cf03c800000c400e
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 4134255207
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c00d0000c0000c40f2
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 4134263207
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c00d0000c0000c40f2
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 4134271207
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e030c3c300340320000c0000c40f2
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 4134279207
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f80030f0c00d0000c0000c40f2
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 4134295207
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c00d0000c0000c40f2
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 4134303207
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c00d0000c0000c40f2
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 4134311207
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e030c3c300340320000c0000c40f2
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 4134319207
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f80030f0c00d0000c0000c40f2
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 4134335207
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c03d0000c0000c40f2
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 4134351207
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c803e0f0c03d0000c0000c4c32
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 4134359207
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00f800f2c03c8c0f2c00c4003d000003000000c7003d
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c33c30033f00cf00f0f03c3c000cc0030c00cc3c3
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 4134375207
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf00f833d03c833e0cc4cc000c4f000000c00030003d
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 4134391207
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e0f0c03d0000c0000c40f2
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 4134399207
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c03e030c3c300f40320000c0000c40f2
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 4137455207
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03f83c330c4c0d000300000c40f2
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 4137535207
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03f83c330c4c3d0003c0000c40f2
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 14342247227
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f203383c3303003100030000030c31
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 14358247227
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff03c8c313cc40ce3c330c030303000003000cc00031
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 14361447227
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff03c83313cc40ce00c4c0c3c333000003000c300c31
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 14374247227
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03100030003030c31
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 14380647227
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31f0cbc0c00030003030031
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffcfef0f80fe33f83c3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 14390247227
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c43f0c000c4c3c000000c00000f00300c
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc03c3003fc00fe0fcc400f2033c80cfe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 14393447227
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33300c00030000030c0c
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc7031cf30fcc00c4c31
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c901tll c901tlr
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303fc3fe03fb0fecfcb0f233c83f23fcb3fe
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 14396647227
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c313f303cccf30031c330c0c033000c0003000c030ccc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff3c33f0f0ffc3f8ff203f83f2c3c8cf2cfc83c3
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 14399847227
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03100030003030c31
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 14339055247
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303ff0f2c0340f200c40003030cccc0c4cf2
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 14339071247
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c800dc03403233300310000c003033031
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf0cfc3030f0c30f0c03f
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 14339095247
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf2c0340f20f0c031c0c4c0c0000c00333000d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 14339111247
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03c8cf20f0f031c034ccc0000c0c00c4c32
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 14339151247
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03d30c80310000c0c3333031
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc333c83c3cf0c0ff
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14339175247
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73313f30031c0c4c0c3c30cc000000c03f00ccc
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33c8ff20f0f0fdcff433dcfc703dccf40f2
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 14339191247
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f233c83c300c70310000c0c333303d
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14339063267
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2c00c4c00d300cb300c0000330000c0300031
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc03f003fc33c30c30f30c300f0f33c3
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 14339071267
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03cb0032300340032300c8000d000c700310c03000000c0033000cc033000d
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff003ff00ffc00ff33c3000fcc03f30f0c03c3c0f0c30c3c030cc0c3cc30c33c3
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14339079267
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80003300c800f2c03c80031c00c4300c000033000cc030c00d
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ff303ff33c3300fc00ffc0f0cc3c30c30f30c300f0c33c3
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 14339095267
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f003fc30c3300c800f200f0c00310003730000000030000c030c00d
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 2) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 14339111267
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff003c830c300f0cc00d300c8300c000033000000c43032
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 14339119267
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000f00f2300c800f2303c80031c00c4300c000033000cc030c00d
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303fcc03f0cf0f33c3003fc03c3c0f0c30c30c00f3003cc30cc3c3
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 2) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 2) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14339135267
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f003fc00f20c30c03c3000c4c03d0000330000c030c032
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14339151267
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff300fc00ffcc30c00f20c30c03c3300c80031300f4300c000033000cc0333032
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14339159267
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c000f00f2300c800f2303c80031c00c4300c000033000cc030c03d
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03fcc0ffccf0cc03f003ff03c330f0f30c3cc00c30c300f0c33c3
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 14339175267
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d00cc4c03dccc33300c0cc300031cf3000cc00f30030c0000033000cc300300c
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccff303fc0cff300fc33c3ccf0c00ffcc30cccf20c30cc0f2300c800f2033c803c3
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 14339199267
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f003fc00f20c30c03c3000c4c03d0000330000c030c032
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 14339047287
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cb00f2303c8003100000300ccc0330031
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffccf0c00ffc03fcc3c33000c03c3c0f0c33c3
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 14339047327
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c330300000030031
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 14342247367
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c300c400030300f2
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 14345447367
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c300c400030300f2
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 14351847367
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c0f20000c0c00c400e
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 14358247367
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c300c400030300f2
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 14361447367
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c300c400030300f2
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 14367847367
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0c0f20000c0c00c400e
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 14380647367
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0f0cc320000c0c00c40f2
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14383847367
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f80003303c8003ec00fb0031003cb300c00000300c000c700f2
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ff303fc33c3ccf0c00ff00f0f03c33000c3003cc00cc3c3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 14390247367
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f200f83c33c3003100000c03030331
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 14393447367
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf83f200f83c303c4fcc00c4f0c0000c0c33300f2
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 14396647367
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00f83c300c400030300f2
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 14339095427
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc00d30340f200f0c3c0000c00f000031
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 14339103427
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30340f20f0c0310003c0030f000d
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 14339175427
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f20f0c0fc0003c0030f0031
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 14339183427
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff0031f0f0cfc0003c0030f3cfc
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f20fc83c30ff4ffd03f4cfdf3f7ffd
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 14342247447
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb3031c00c430313c0c4303ccc0f3003c00000003c300f00031
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff33c330f0c33c3003ff30ce00f0cc0ce0033b00ce0c33b03c3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 14358247447
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff310c3c40c31000c4f0313f0c4033c03cf0303c000000f000f0f03f3c
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc3fce00f380fce00f0c00f20c3383ff10cfc4f3f13ffc43cce
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 14374247447
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef3f83c300c7c310000c3cf0f00f2
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 14380647447
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff0f0ccfef3f80ff03cbc31f0cbc3c0000c3c00c7c3e
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 14339047467
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3c303fccff00c7c320000c3cf0f00f2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 14339047487
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cb00f2f03c8003100000303ccc0f30031
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff3cf0c00ffc03ff03c3f000cf00300f0fc3c3
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 14339047527
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03c80310cc43c30ff00fc33f0c3c00003c03cf0ffc
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 14342247567
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0c031000003c30f00f2
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 14358247567
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80ce0f0cf3c000030030f0031
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 14361447567
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80ce0f0c0310000c3c3cf0331
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 14374247567
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f00f2
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 14380647567
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff3f80fe33f83c330fbc3203cbc3c0000c3c00c7c3e
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 14390247567
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff80f203f83c300c4cfc3ff0c3c00003c03cf0331
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 14393447567
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe0fc80fe0f0c0310fc4cfc0000c3c3ff00f2
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 14396647567
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0f0c03103c8cfc0000c3c3ff03f2
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 14399847567
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f00f2
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 14339047587
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff00c400030f00f2
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15625455207
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f203383c330c400d000300000c4c0d
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 15628655207
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc0c300380ce0f0cc0d00c8031000300030c40f2
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15631855207
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0ce0f0c03f30c4c0d000300000c40f2
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15638255207
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff03c8c0d3c340ce30c70c000c43000003000cc00f31
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 15641455207
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff03c8c0d3c340ce0cc403130c73000003000c300f31
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 15644655207
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320cfc43ff10c034303100000c000000c430f1
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f0c033f03cfc0fce003c800ce00f380cc3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 15647855207
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0c0c0c30f0cc0d03c8031000300030c40ce
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 15657455207
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0cc31000300000c4c0d
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 15660655207
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23037c0df0c8c31000300000c7c31
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffcfef0f80fe33f83c3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 15663855207
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0ff0f0ccfef3f8c3f03cbc313034031000300030c40fe
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 15670255207
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc4303103cc4c3c000000c00000f000031
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc03c3003fc00fe0fc3400f2033c80cfe
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 15679855207
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0cc31000300000c4c0d
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 15619063207
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303ff0f233340f2c03400000c70313034cf2
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 15638271207
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc703130c4f31cc00f000000c000c00031
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0320ccb3323334fcdc034c0d3c34032
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330c3cecf380c3cc380ce33cb3f2c03b0ce
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fcf0cfc300ff33f
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 15670271207
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc703130c4331cf00fc00000cc00f00031
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8ccd3f370320c3730d33c4ff13034f0d
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff80fec3f83fecfcb03ec3c8cf20fcb33e
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03f0f0f3c33f0f33f
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 15619079207
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cb00f2303c8300d000000031c00c7300d
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffccf0c00ffc03fcc3c33000c03c3c0f0c33c3
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 2) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 15619095227
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c40000030c0d
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 15619095247
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c40000030c0d
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 15619095287
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0cc0d000000c00c40f2
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 15619095327
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c40000030c0d
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 15619095347
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c40000030c0d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 15619095387
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0030f0cc0d000000c00c40f2
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 15619095427
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30340f20f0c0310000c0000f000d
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 15619095467
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0cc0d000003c00c4c32
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 15619095487
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c80003cc03400f2c03c80031c00c7003c00000003c300f0300d
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ff303fc33c3ccf0c00ff00f0f03c33000c3003cc00cc3c3
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 15619095527
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0d03c83c300c433100000c000f0c0d
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 15619095547
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0fc8fcd03c83c33c340f1303433c000003c00c4ccd
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 15619095567
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c400000f0c0d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 15619103207
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c3003400000c4c0d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 15622311207
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c3303400000c40f2
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 15619135207
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c4000f000c3d
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 15619151207
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3c303fccfff0f7c32000003130f40f2
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 15619159207
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cb00f2f03c8303d000000031c00c7303d
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff3cf0c00ffc03ff03c3f000cf00300f0fc3c3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 15619175227
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0c031000000c0330c3d
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 15619175247
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff0cf4f3d03c833100f40cc00000c000c4c3d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 15619175327
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf40f20f0c03100003000330c3d
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 15619175347
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf40f20f0c33100000cc00c4c3d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 15619175427
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f40f20f0c0fc0003c0030f0031
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 15619175447
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c400003f0c3d
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 15619175527
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03c8cfd3ff43c330f40310cc40fc00003c00ff0f3d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 15619175547
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff40f20f0c3f130f43fc00000fc00c4cfd
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 15619175567
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03c83f20f0cc3d33f43fc00000fc00c4ffd
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
