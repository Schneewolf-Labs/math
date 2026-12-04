import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def c920M : Machine 4 := unpackMachine4 486304477
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003010ffc0000c003300cf00f3c000f0000c030300c3c033f0
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc3000f8033e03cf8003200cc803cd00f0400cd03f340f32
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 486312477
noncomputable def c921tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c033000c303030c3330
noncomputable def c921tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccfc0ff00030c0c
noncomputable def c921tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c921tlll c921tllr
noncomputable def c921tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c921tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c921tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c921tlrl c921tlrr
noncomputable def c921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c921tll c921tlr
noncomputable def c921trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cdc03430dcc370cd
noncomputable def c921trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f200fb0f20ccb33203c83f2
noncomputable def c921trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c921trll c921trlr
noncomputable def c921trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3feccf80fec3fb3fe
noncomputable def c921trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cc0cf03030ccc3
noncomputable def c921trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c921trrl c921trrr
noncomputable def c921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c921trl c921trr
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c921t⟩
theorem c921tlll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlll.values = true := by
  decide +kernel
theorem c921tllr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tllr.values = true := by
  decide +kernel
theorem c921tll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c921tlll c921tllr (by decide +kernel) c921tlll_closed c921tllr_closed
theorem c921tlrl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlrl.values = true := by
  decide +kernel
theorem c921tlrr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlrr.values = true := by
  decide +kernel
theorem c921tlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c921tlrl c921tlrr (by decide +kernel) c921tlrl_closed c921tlrr_closed
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c921tll c921tlr (by decide +kernel) c921tll_closed c921tlr_closed
theorem c921trll_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trll.values = true := by
  decide +kernel
theorem c921trlr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trlr.values = true := by
  decide +kernel
theorem c921trl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c921trll c921trlr (by decide +kernel) c921trll_closed c921trlr_closed
theorem c921trrl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trrl.values = true := by
  decide +kernel
theorem c921trrr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trrr.values = true := by
  decide +kernel
theorem c921trr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c921trrl c921trrr (by decide +kernel) c921trrl_closed c921trrr_closed
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c921trl c921trr (by decide +kernel) c921trl_closed c921trr_closed
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 486344477
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0c040f000c0c30f0c000c
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3ef0f803203f4cfdf3f403e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 486392477
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccfc0ff030330f033c0f3000c0c3003c03f0
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f070c13c040c10f04fcc0c043ccc330ccccf33301
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc80f20ccb332c3cb3fd00cb0fdccf40fd0ff7032
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 489440477
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040ccc330c01c3c000c00c303003c300c
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c03200f80c30f073c103070c13304fc1
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 1772640477
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 5612640477
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030c00f00f803230c800303040010c0400c00c00f003303c1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 8172640477
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3040cc100f30030103c04000c00c3000f0000c0033000fc000cc
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c30cf003f800c300f0c00f2000f8303203f0400323c0c8303e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 9452640477
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 10732640477
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc0c040c1003030c00c00f00fc00cc
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f23ccbf3230cbc320cc80f2
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80c30f0cccf
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 12012640477
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100c83010f30001030400c0c300f000c03300fc00cc
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e0fc8ff2ffc80f233c8f32f0c8332fccbcf2
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c33ffbffe000ccfef3fbf3e0cf8f3e03f83fe
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cf0ffc3fc0f003cc0f0c3c0cf
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 20972640477
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c100f30030100304000c000c000f000fc000cc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff003f800c3003fc003e000c830323c0c8303e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22252640477
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0ff00c8c3200f8301030400c00c00f003303c1
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 23532640477
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320fc803203043c130c80cc0f303f000c00f00030301
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c3fff80c303ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 24812640477
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e30c83c100cbc320c040cc0f303f000c00f000300c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff030cffefffbcfe03f8cfe0ff83c3
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 495848477
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 495856477
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0400d00f80010c0400c00c00f003300c1
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 495864477
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 495872477
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f800d00c800303040010c0400c00c00f003303c1
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 495888477
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 495896477
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03030c0320f0400d00f80010c0400c00c00f003300c1
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 495904477
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c3003403200f8301030400c00c00f003303c1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 495912477
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c0c300f800d00c800303040010c0400c00c00f003303c1
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 495928477
noncomputable def c943tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c30330f000c0c3003c0cf0
noncomputable def c943tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04f013330301cc040c1
noncomputable def c943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c943tll c943tlr
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f03ec0c803e300f3fdc3f43fdccf403dc0f433d03f4032
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tll_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tll.values = true := by
  decide +kernel
theorem c943tlr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tlr.values = true := by
  decide +kernel
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c943tll c943tlr (by decide +kernel) c943tll_closed c943tlr_closed
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 495936477
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c330c010c0400cc0300f000c3030c3c00cc
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c300c803e300cfc100f43c1c304cc1cf0703d
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 495952477
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 495968477
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 495976477
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 495992477
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300f403200f8301030400c00c00f003303c1
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 799904477
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1c030c0100c30300033c01
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc03300c800ec03b033
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 14851112477
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cc1f304c0dc0300c100c0c3000330c1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300fcf3300c8333cccff33
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 783976477
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0300cc00c303000330cc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc00e00cc0f303f70fdcf04fc130f4032
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 815976477
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0300cc00c303000330cc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03200f8c3330f40fdcf04fc1ff070fd
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 799984477
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c000cc0330c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cff3303cf333033b0ce0cccf33
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 8451192477
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf430c00c033000300c1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3f200c833203c80f3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 12291192477
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c000cc0330c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ff330ccf3333ccc0f3
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 9807840477
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103040ccc3330f000c00f00030301
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f30038c0e3f0403230c8033
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 22607840477
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070cc00c000c03300c1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fc03330c800e303b033
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 870304477
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334fff00003000c10cfc0f3f0000c0f0300c3c03ff0
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc0f3e0fcf800f303cc8303e03f343fcd000c8033e
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 8556640477
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032f0c80f23c33f0c00c000c0c300c1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c0f3f0f8cfef3f83f3
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21356640477
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f3030403200c000c0f33c32
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8559840477
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0320304032f0c830c3c30c0c00c000cf033f0c
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff30fccff3f03c0f333cfcfef0f8cfef0cfcf3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21359840477
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100c8fccff300c1c3303cc00c000c03333cc
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f3c3ccc3fc3f8c3300f8c3e03fbc33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 14979088477
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0320304ccdf33430c3c3000c00c3c30f033f0c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff330ffc3ff3cc3f3c3c80f333ccff3
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 14979096477
noncomputable def c964tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e767d90f26b9d9f643c62e601d90f26b9807643c001967d90f18b9800040c9ae600010326b98000180000000006008b9800018000080001030006007643c
noncomputable def c964tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b9da967d09ae76a59f418b9d9f67d09ae767d9f400065a967d062e601d9f426b980767d062e76a590f26b9da9643c001801d9f4000659f67d0
noncomputable def c964tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1705600060) c964tlll c964tllr
noncomputable def c964tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b3d8c40003ecf63100196a5a8b58b9da96a2d9ae76a5a8b400659f6a2d62e767da8b58b98076a2d00003b518440020076a2d9ae601da8b66b9d9f6a2d
noncomputable def c964tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735d2cfb4d03163b52d340c5becfb4d5cd6fb3ed340c5d2cfb4d5cd6000ed340c58ecfb4d0000fb518c400052d46310116000ed357358ecfb4d
noncomputable def c964tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86832689) c964tlrl c964tlrr
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c964tll c964tlr
noncomputable def c964trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x310fb3e3697343ecf8da5cd0000e3680c40ecf8da5cd03b3e36804400003825cd00000e080c5d2d4b4d0316fb52d35735bed4b4d5cd74b52d340c400038da
noncomputable def c964trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x200075a362e6001d68d73452d48da0116000267d735800099f0310fb523697343ed48da5cd14b3e3680c40ed48da5cd03b523680c452d48da
noncomputable def c964trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52700182746) c964trll c964trlr
noncomputable def c964trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc580039c75cd6000e71c0065a915a362e76a4568e6b9da915a3001967c568d8b9d9f15a3001801c568d8b980715a39ae601c568e6b9d9f15a3
noncomputable def c964trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5d2d49c75cd74b5271d7358ed49c70316fb5271d735bed49c703174b3e71d735d2cf9c75cd63b3e71c0c5becf9c75cd6fb3e71c0c58ed49c7
noncomputable def c964trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53031532999) c964trrl c964trrr
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661134923171) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594924813133) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb0076a5a8fb5076a52cf7d9e3b3c0018000), (unpackWindows 8 3 5 0x9ae6c5cc0062e6b0316022c0020000), c964t⟩
theorem c964tlll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlll.values = true := by
  decide +kernel
theorem c964tllr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tllr.values = true := by
  decide +kernel
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1705600060) c964tlll c964tllr (by decide +kernel) c964tlll_closed c964tllr_closed
theorem c964tlrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrl.values = true := by
  decide +kernel
theorem c964tlrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlrr.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86832689) c964tlrl c964tlrr (by decide +kernel) c964tlrl_closed c964tlrr_closed
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trll_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trll.values = true := by
  decide +kernel
theorem c964trlr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trlr.values = true := by
  decide +kernel
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52700182746) c964trll c964trlr (by decide +kernel) c964trll_closed c964trlr_closed
theorem c964trrl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrl.values = true := by
  decide +kernel
theorem c964trrr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trrr.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53031532999) c964trrl c964trrr (by decide +kernel) c964trrl_closed c964trrr_closed
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661134923171) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594924813133) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21420640477
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800c103f0400cc000c003f00003003cc
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc303f003fc00fe3c0c8003e0c0f800f3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 22659088477
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cd0f3430c00c033000300c1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3f303c83f203ccc3f
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 22659112477
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20ccc3323f3403203c80cd333430c00c000c03043cd
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1033472477
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc00ce000cc003203f04000d0003800c100f300001000300030003c003f00033003c1
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1033552477
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f300038003d000c800ce0030403cc00004000c000c003f0003300fc1
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 3599840477
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30003c0fc1000c800ce00f300001000c003f00003000c1
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 18959840477
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3033003cc00ce000c8000e000cc03c100f3000c1000300030003c003f0003300fc1
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 2) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1062240477
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30f3000c8c032003f803cc00304000c000c003f00c0300fc1
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1065504477
noncomputable def c973tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033f033fc303f0000c0c03000fc0c3f0
noncomputable def c973tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3303cc30f30cccc30030cf0c3033003cc
noncomputable def c973tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c973tlll c973tllr
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3343f0d0c3343fc1c3f04cfc10c03433c10c3043cc100304cfcc0c0043f01c03040fc1
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c973tll c973tlr
noncomputable def c973trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc80f32c3cc8003203f370fcd0ff370032
noncomputable def c973trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8033ec0cf80c3ec3fc8003ec00fb0c3e
noncomputable def c973trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c973trll c973trlr
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccccf30f3cc0cf3c03ccc0f3c33cf0ffec0ff80ffec33f800fec03f80cfe00ff800f3
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c973t⟩
theorem c973tlll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlll.values = true := by
  decide +kernel
theorem c973tllr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tllr.values = true := by
  decide +kernel
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c973tlll c973tllr (by decide +kernel) c973tlll_closed c973tllr_closed
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trll_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trll.values = true := by
  decide +kernel
theorem c973trlr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trlr.values = true := by
  decide +kernel
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c973trll c973trlr (by decide +kernel) c973trll_closed c973trlr_closed
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1065584477
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc303d000c800fe00f3000c1000c003f0000300fc1
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 6188640477
noncomputable def c975tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0330c3f00003000cc303c003f0000c000f0c03c303f0
noncomputable def c975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c100f0703c130f0400c100f3303cc30f3300c1
noncomputable def c975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c975tll c975tlr
noncomputable def c975trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8003ec00f8303e000c83032c3f04cfc10ff04f032
noncomputable def c975trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3003c00cfc033f00f3000cf0033003cc000f
noncomputable def c975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c975trl c975trr
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c975t⟩
theorem c975tll_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tll.values = true := by
  decide +kernel
theorem c975tlr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tlr.values = true := by
  decide +kernel
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c975tll c975tlr (by decide +kernel) c975tll_closed c975tlr_closed
theorem c975trl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trl.values = true := by
  decide +kernel
theorem c975trr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975trr.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c975trl c975trr (by decide +kernel) c975trl_closed c975trr_closed
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 8748640477
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x441f6da6404107db699114c80f6a4c223203da93208c80f6a4ca53203da9300081f6d5a000207db50b000000ed79000000000600002000040c00087db568000200ed43c
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcce60000e0919980003820001b6ae0440006dab84101100000e0810400f6a640000000c80694a1f6da6482287db699114a1f6da64011003da9900001daf201
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 586832861796) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x299a0007dda8232001e7ba08a0007ddaa52803ef2d888a0007dda4668001f76888a00fbcb6822803ef2d80440007cb6a666000267888c800099e041003ef2d914a00fbcb6
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x453203edb4e94c80fb6d3041003edb4c88c80fb6d3823203edb4c88c8007b4f8232001ed3d1998007b4fa532001e7b800200076a3a666001ed3c04400fb6d3
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1188766448110) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209435949470) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3eda03b40038000), (unpackWindows 15 3 5 0x14a6514cc11922334a5114a411422294ccd1998010041002200020000), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 586832861796) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1188766448110) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209435949470) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 11308640477
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c10f040320c300cc00c03f000303cc
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 12588640477
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3203043c100c830c03303f000c00f000303cc
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c978tll c978tlr
noncomputable def c978trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3fff80330ccfcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c978trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303fc0f0c3c0cf
noncomputable def c978tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c978trl c978trr
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978trl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trl.values = true := by
  decide +kernel
theorem c978trr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978trr.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c978trl c978trr (by decide +kernel) c978trl_closed c978trr_closed
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 15148640477
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcb33cc003040fc13c03003cc000c003f00003033cc
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ff003ccf0f30c3fc00fe3c0c8303ecc0f8c0fe
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 21548640477
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30ff3c0c8303e003f800c103f04000c000c003f000f300032
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 24108640477
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e00c8c32f0c83cc030400c00c03f003303c1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cc3f303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 25388640477
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f83cc030400c00c03f003303c1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe03cc3fe33fbcfe3ff83f3
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 3631840477
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000400c100f3303cc30f30c3f00003003f0000c30030c0fc3000c
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f30c03c00fec03f800f333f043fc1303040fc1c3f040032
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 4911840477
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc300f300c800fe003cc00c103f04000c000c003f000f300032
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1097440477
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f04032003800100c000c03300c1
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1103840477
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e00cc0c100c000c03303c1
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 1126304477
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100f04000c003300ccc0f3c033f0000c030300c3c03ff0
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc033e03cf800f300cc80f3200f340fcd000c8003e
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1126312477
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc33330c303030c3c30ff00030f3000c0c3033c300c
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdcf04fc103370c13304fcc0f333cc03043c1
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfb33ecfc803ec0f80f2c3c833200cb032ccc83f2
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcf3333ccf3fec3f83fe0ccc0f3
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1126392477
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f73c13f070c13f300c10f043ccc330ccc303003030c000c03333cc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cff80f333cf0fec0f80fec0c83fdcff403200f83fe
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1129440477
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070cc300700c00c303000300cc
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03e03ccfc133043c1cf04032
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 2412640477
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3200f80f303043c100c000c0330032
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 6252640477
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00f803303cc3c100c80cc00c000c0304c32
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 8812640477
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10330403c100c3000cc000c003300003003cc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c00f300fcc00cf000f8303e0c0c8f032003c800fe
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 10092640477
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf00c8c3200f8301030400c00c00f003303c1
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 11372640477
noncomputable def c995tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203043c100c80cc00c000c0c303cc
noncomputable def c995tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c995tll c995tlr
noncomputable def c995trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c995trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c995trl c995trr
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tll_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tll.values = true := by
  decide +kernel
theorem c995tlr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tlr.values = true := by
  decide +kernel
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c995tll c995tlr (by decide +kernel) c995tll_closed c995tlr_closed
theorem c995trl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trl.values = true := by
  decide +kernel
theorem c995trr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995trr.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c995trl c995trr (by decide +kernel) c995trl_closed c995trr_closed
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 12652640477
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc83c100c8c3203303cc00c000c0c300c1
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3ef3c83f2fcc80f233c8ff2
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfffe00cc333f3f83fefcf80fe33f8ffe
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3c3ff0f303fc0f0c3c0cf
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21612640477
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0400c100f0400cc000c003f00003003cc
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00f3003fc303e0c0c8f032000f800fe
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 22892640477
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3200f80f303043c100c000c0330032
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 24172640477
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e30cbc320fc80c10f040cc00c000c0f30032
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f30fcc0ff0ff8ffe03f8cfef3fbffe
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 25452640477
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03f803e30cbc3230f80c10f040cc00c000c0f30032
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 1135848477
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 1135856477
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f80c10f040cc00c000c000400d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 1135864477
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300cd
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1135896477
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc0f3033403200f8301030400c00c00f003303c1
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1135904477
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3200cc800cd00f340fcd0333000c1000c0000c0033003c1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc0cf30f3cc33f30c0cc00f3000f8033e03cf830f3
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1135928477
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103330cc00c000c3030ccc
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf03e30cc0f300cb032c3f43fdcff403e
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1135936477
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0300cc00c303000330cc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03200f8c3330f40fdcf04fc1ff070fd
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1135944477
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc3330f803200fbc3e33f43c103f40cc00c000c0307cfd
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1135976477
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3303043c100c000c03300fd
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part087
