import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3308M : Machine 4 := unpackMachine4 3877589277
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffec0f8c3ecfc8ff2ffc83fe
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 16677589277
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f203f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe30fbc3e3fcbff2c0f83fe
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 23077589277
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0f8c3ecfc8ff2ffc83fe
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 3878389277
noncomputable def c3311t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff80fcf0cfc8c03e0c0f800f1303f4f030000c330300c33030fd
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3311t⟩
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 2) c3311t.values = true := by
  decide +kernel
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 8998389277
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff80fcf300f833f20ffc8303e303f40f31003c4f030000c330300c33030fd
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 16678389277
noncomputable def c3313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc8f3f2303f7c0fd0c3f4f0ccfc330f030000c330300c33000f1
noncomputable def c3313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3fe03ffc3fff00ff833fe300fbc03e0c0f8f3fe
noncomputable def c3313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c3313tl c3313tr
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3313t⟩
theorem c3313tl_closed : every (GhostNGram.checkLocal c3313M c3313S 2) c3313tl.values = true := by
  decide +kernel
theorem c3313tr_closed : every (GhostNGram.checkLocal c3313M c3313S 2) c3313tr.values = true := by
  decide +kernel
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 2) c3313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c3313tl c3313tr (by decide +kernel) c3313tl_closed c3313tr_closed
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 20518389277
noncomputable def c3314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b8e39aed522e38e6bb54001abaa5d30f68aea974c014e39aed500004d75180001a000dd31ae380001800000000060005380001808b8e0000600f68800374c
noncomputable def c3314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d17000399d000abaa66740002ea3281000a000e6740d7000399d6b8f35d53622e3cd754d86b8e99aed522e3a66bb54014f35d53600000003281
noncomputable def c3314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22454647636) c3314tll c3314tlr
noncomputable def c3314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa7b00738ae71ec01ce2b80005533696035d35d4e9ad174d753a6b45c0000e38002cd7538eb45cbaa6674002800038e035c0000e380000073696
noncomputable def c3314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa7b266bac771ec99aeb1c000266bab729ec39aeb1dc7b0e6bac7001b54cd6e8f68d5335ba71ed54ce2b800680735ba3da201cd6e80000e6bab7
noncomputable def c3314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720301668526) c3314trl c3314trr
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57762552221) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9aeb54cc039a66b1cd6baa40018000), (unpackWindows 11 3 5 0xe3d8a7b1ed1b45c06b8006c5c76b8e029c0028000), c3314t⟩
theorem c3314tll_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tll.values = true := by
  decide +kernel
theorem c3314tlr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tlr.values = true := by
  decide +kernel
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22454647636) c3314tll c3314tlr (by decide +kernel) c3314tll_closed c3314tlr_closed
theorem c3314trl_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314trl.values = true := by
  decide +kernel
theorem c3314trr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314trr.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720301668526) c3314trl c3314trr (by decide +kernel) c3314trl_closed c3314trr_closed
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57762552221) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 1315349297
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e0ffb3fe03c70f100c3c303330cfd
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 2595509297
noncomputable def c3316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13333ccc00c3030f0c0031
noncomputable def c3316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefffbc3ef3f4c0230f83fe
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3316t⟩
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  decide +kernel
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 2595669297
noncomputable def c3317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec03cc3e33f4c020ffb03103c4ccc00c3c3000c70f1
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3317t⟩
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  decide +kernel
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 2595829297
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffb00f30fb00230083fe33f40f1c3c4ccc00c3c3000c4002
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 2596629297
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5713add828a0000c080000003281000a000ea95f050013abd002f3ae26c00078003854000000006000548000180829e0002661f050000281
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e0000143c0f80275c2a00015c32ef8007ceb8642000a0001239f05000679600015318c080004ea6302000189d4c080000075796
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25977602) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275c627504eb5c4c009cea6a98c63180018000), (unpackWindows 5 3 5 0x1f0001ef8280028000), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 2) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25977602) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 2596789297
noncomputable def c3320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c3fe3008c3ecff80f1c3c4ccc00c3c3000c4cfd
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3320t⟩
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  decide +kernel
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 2597109297
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb00f30c8c3e0ff80f1c3c4ccc00c3c3000c4cfd
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 2597269297
noncomputable def c3322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7ccc00c3c303330031
noncomputable def c3322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fe30cbc3230fb3fe
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3322t⟩
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tl.values = true := by
  decide +kernel
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tr.values = true := by
  decide +kernel
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 2597429297
noncomputable def c3323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c7ccc00c3c303330031
noncomputable def c3323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fe30cbc3230fb3fe
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  decide +kernel
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 2597909297
noncomputable def c3324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fcff800f30f8cfd30c83fe03c4ccc00c40cc00c3c30c3330f1
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3324t⟩
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  decide +kernel
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 2598069297
noncomputable def c3325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fc3330031003c730cc000c0f0300c330f0cc
noncomputable def c3325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f4fff1fffc43ff1c3fc4cff1f3fc73ff1
noncomputable def c3325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3325tll c3325tlr
noncomputable def c3325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe30fcbc3f20c0f803f20c3f730fd0c0cb03f2
noncomputable def c3325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003ff3fe3003f33fe30ffbc3fe0cff8f3fe
noncomputable def c3325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c3325trl c3325trr
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3325t⟩
theorem c3325tll_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tll.values = true := by
  decide +kernel
theorem c3325tlr_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tlr.values = true := by
  decide +kernel
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3325tll c3325tlr (by decide +kernel) c3325tll_closed c3325tlr_closed
theorem c3325trl_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325trl.values = true := by
  decide +kernel
theorem c3325trr_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325trr.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c3325trl c3325trr (by decide +kernel) c3325trl_closed c3325trr_closed
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 2) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 3875509297
noncomputable def c3326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec03c00230f83fe03c70f100c3c303330cfd
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3326t⟩
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  decide +kernel
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 3875669297
noncomputable def c3327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffb00f30f800230083fec3c703103c4ccc00c3c3000c4cfd
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3327t⟩
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  decide +kernel
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 3875829297
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec03c00230f83fe03c70f100c3c303330cfd
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 3876309297
noncomputable def c3329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c3030f0c3ccc
noncomputable def c3329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefffbc3ef3f400230f83fe
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3329t⟩
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  decide +kernel
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 3876469297
noncomputable def c3330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf430fd003c4c03d00cf4c03100cc430cc000c0f0300f330c331
noncomputable def c3330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003cc30fcf308303e00ff80cc2c330830c2cc00b00c2cc3083cc2
noncomputable def c3330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c3330tl c3330tr
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3330t⟩
theorem c3330tl_closed : every (GhostNGram.checkLocal c3330M c3330S 2) c3330tl.values = true := by
  decide +kernel
theorem c3330tr_closed : every (GhostNGram.checkLocal c3330M c3330S 2) c3330tr.values = true := by
  decide +kernel
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 2) c3330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c3330tl c3330tr (by decide +kernel) c3330tl_closed c3330tr_closed
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 3876629297
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00b0002300083cfd003f430fd000083ccc3fcc030cc0f0c000300c0c0f0303f0c000f1
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f3003ccc0f0f0f8003e0c0f803fe00f0b0f0233c083c02c3008cc0203c0b03c2
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 2) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 2) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 2) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 3877109297
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3fe3ffbffeffc8c3e0fcb3f23fc83fe
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 3877269297
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7ccc00c3c303330c31
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fe00cbc3230fb3fe
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 3877429297
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fe30cbc3230fb3fe
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 1) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 3878069297
noncomputable def c3335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec03c03230f83fe03c70f100c3c303330cfd
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3335t⟩
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  decide +kernel
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 5219349297
noncomputable def c3336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03cc3e0ffb3fe03c70f100c3c303330cfd
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3336t⟩
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  decide +kernel
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 5411349297
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03cc3e0ffb3fe03c70f100c3c303330cfd
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 5539349297
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c3030f0c3ccc
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffe000c3fef3f4c3ef0fb3fe
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 5731349297
noncomputable def c3339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00f3fe000cc0330fb0f133f4ccc00c3c3003c43fe
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3339t⟩
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  decide +kernel
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 6051349297
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfffe0ffb3fe3ff8033
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 6179349297
noncomputable def c3341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3333cc0c330f00cfc03330cc3c3c0c0f0f03c000f0000c0f030c03c3f0f0
noncomputable def c3341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f4f3f10cfc733f1fcfc703f130fc700f1fcf3000f100fc7c3f1
noncomputable def c3341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3341tll c3341tlr
noncomputable def c3341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fe03ffb03fefc3f803fe30ff830fecc3fbf3fdccff4f3fd0c0f8f0fe
noncomputable def c3341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033f000fc00cfc0333003cfffeffff83ffe33ffbcffecfff80033
noncomputable def c3341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c3341trl c3341trr
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3341t⟩
theorem c3341tll_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tll.values = true := by
  decide +kernel
theorem c3341tlr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tlr.values = true := by
  decide +kernel
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3341tll c3341tlr (by decide +kernel) c3341tll_closed c3341tlr_closed
theorem c3341trl_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341trl.values = true := by
  decide +kernel
theorem c3341trr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341trr.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c3341trl c3341trr (by decide +kernel) c3341trl_closed c3341trr_closed
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 2) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 6243349297
noncomputable def c3342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03cc3e0ffb3fe03c70f100c3c303330cfd
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3342t⟩
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  decide +kernel
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 6371349297
noncomputable def c3343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe00cccfd30f83fe3f300f100c3c3033330f1
noncomputable def c3343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3fcc00fc3cc3f3cfcf00f
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3343t⟩
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tl.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tr.values = true := by
  decide +kernel
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 7715509297
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc3e33f43c20ff8ccc03c7c3000c0c3003300fd
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 7715669297
noncomputable def c3345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03ccfd0f08c3e33300f100c0c30f0c00fd
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3345t⟩
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  decide +kernel
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 7715989297
noncomputable def c3346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40fdffc0ccc3f30f30fcc3c3000c0c300cc3cf0
noncomputable def c3346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf3cf83fe3ff43c230fb00f
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3346t⟩
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346tl.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346tr.values = true := by
  decide +kernel
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 7716309297
noncomputable def c3347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c7cf0ffc0ccc0cc0f3000c0c30f0c3f30
noncomputable def c3347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30f8f3e33f4ffd0f083fe
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3347t⟩
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tl.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tr.values = true := by
  decide +kernel
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 7716469297
noncomputable def c3348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d03f43313330fcc03c7f30f3c3c3000c0c303cc3ff0
noncomputable def c3348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0ffb00fcc3cfc230f8cc23ff40c20f08f3e
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3348t⟩
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  decide +kernel
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 7716629297
noncomputable def c3349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f7ff03330fcc3cc3f3000c0c30f0c3cf0
noncomputable def c3349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3fec03f30f0f08c3e3ff40020c08f3e
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3349t⟩
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  decide +kernel
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 7717109297
noncomputable def c3350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03ccfd0fc8c3e33300f100c0c30f0c00fd
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3350t⟩
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  decide +kernel
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 7717269297
noncomputable def c3351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03ccfd0fc8c3e33300f100c0c30f0c00fd
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  decide +kernel
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 7717909297
noncomputable def c3352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3ccc0ff3003fc03c30000c030303c0c0fc30
noncomputable def c3352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f40ff1003f4ffcc0f330fccc3cf3000f1
noncomputable def c3352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c3352tll c3352tlr
noncomputable def c3352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0f0fff8c00ff003c03fe00fc8303e0f0f833fe
noncomputable def c3352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fcccff0f3fcf0f30c3fc30f33c3fc0cf
noncomputable def c3352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c3352trl c3352trr
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3352t⟩
theorem c3352tll_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tll.values = true := by
  decide +kernel
theorem c3352tlr_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tlr.values = true := by
  decide +kernel
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c3352tll c3352tlr (by decide +kernel) c3352tll_closed c3352tlr_closed
theorem c3352trl_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352trl.values = true := by
  decide +kernel
theorem c3352trr_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352trr.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c3352trl c3352trr (by decide +kernel) c3352trl_closed c3352trr_closed
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 7718069297
noncomputable def c3353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f0cff8c00f0c0f830fd00fc803fe03fc4f0cc003c4f030000c030300c33000fd
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3353t⟩
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 2) c3353t.values = true := by
  decide +kernel
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 7718229297
noncomputable def c3354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc3cc3f3000c0c30f0c3cf0
noncomputable def c3354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30f8f3e33f4ffd0fc83fe
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3354t⟩
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  decide +kernel
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 8995509297
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4ccc00c3030f0c3ccc
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff8ffefff8c3e33f7cfdf00bc3e
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 8995669297
noncomputable def c3356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c7ccc00c3c303333031
noncomputable def c3356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefff8c3ef3f4c02f0083fe
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3356t⟩
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  decide +kernel
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 8995829297
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7ccc00c3c303330c31
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefff8c3e000b002f0083fe
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 8996629297
noncomputable def c3358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc0230f83fe30c40f100c3c303330cfd
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3358t⟩
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  decide +kernel
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 8997109297
noncomputable def c3359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3ffbffe30fbcfdf0c83fe03c4c31f0c4ccc00c3c30f330cfd
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3359t⟩
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  decide +kernel
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 8997269297
noncomputable def c3360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3ffbffe30fbcfdf0c83fe03c4c31f0c4ccc00c3c30f330cfd
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3360t⟩
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  decide +kernel
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 8997429297
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3ffbffe30fbcfdf0c83fe03c4c31f0c4ccc00c3c30f330cfd
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 8997909297
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3230f83fe30c40f100c3c303330cfd
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 8998069297
noncomputable def c3363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3230f83fe30c40f100c3c303330cfd
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  decide +kernel
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 10275509297
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c4ccc00c3030f0c3ccc
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefffbc3e300bc0230f83fe
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 10275669297
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb00f3008c3e0ff80f1c3c4ccc00c3c30c0c4cfd
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 10275829297
noncomputable def c3366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec03cc3ec008c020ffb0f133f4ccc00c3c3003c4002
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3366t⟩
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  decide +kernel
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 10276469297
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4cfd0cc40f100f7ff03333f3000c3c30f3c0fcc
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0ffb00fcc3cfc230f80c23008f023308f3e
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 10276629297
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd3ff40f13330fcc03f7f30f3c3c3000c0c303cc3ff0
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0ffb00fcc3c03e30f8f0230083020f08f3e
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 10277109297
noncomputable def c3369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c8c3e0ff80f100c3c303330cfd
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  decide +kernel
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 10277269297
noncomputable def c3370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3ffbffe30f8c32f0c83fe33f7c3103c4ccc00c3c30f333cfd
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3370t⟩
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  decide +kernel
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 10277429297
noncomputable def c3371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb00f0ffbc3230f8ffef3f40f133f4ccc00c3c30f330c32
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3371t⟩
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  decide +kernel
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 10278069297
noncomputable def c3372t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003c33fe3003c303e3c0c803f200ff830fd03fc400fd3c33000303c0c030cc003c43032
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3372t⟩
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 2) c3372t.values = true := by
  decide +kernel
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 11619349297
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c4ccc00c3030f0c3ccc
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03f00cffe30fbc3e0ffbffe
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 11811349297
noncomputable def c3374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c03c0030ffb3fec00f0f133f4ccc00c3c3003c4c3e
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3374t⟩
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  decide +kernel
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 11939349297
noncomputable def c3375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03c03cc3e0ff800333300f100c3c300030cfd
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3375t⟩
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  decide +kernel
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 12131349297
noncomputable def c3376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c3fe000cc0303c4cfd00c3c303330c3e
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  decide +kernel
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 12259349297
noncomputable def c3377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f83fe30cc0f100c3c303330cfd
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3377t⟩
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  decide +kernel
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 12451349297
noncomputable def c3378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00ffff83fe3ff8c33f3f40f133f4ccc00c3c30f330c3e
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3378t⟩
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  decide +kernel
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 12579349297
noncomputable def c3379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc30ff0c3c030f3f03ffc0fc0c3c3c0ff30003c0fc30000c0f0303ccc0fcf0
noncomputable def c3379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f830fe0fff43cfd0cff4303e00fc43fcc003c43ccc0c3300ccc0cf3030fd
noncomputable def c3379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c3379tll c3379tlr
noncomputable def c3379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03cfccf3f3ccfc3330cccc3f33f30cc3033030cc003300ff80ffef00cc3c33
noncomputable def c3379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf03c3ccf0f3333ccc0f00c3cc00ff3fcc000f0303cc30f
noncomputable def c3379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c3379trl c3379trr
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3379t⟩
theorem c3379tll_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tll.values = true := by
  decide +kernel
theorem c3379tlr_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tlr.values = true := by
  decide +kernel
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c3379tll c3379tlr (by decide +kernel) c3379tll_closed c3379tlr_closed
theorem c3379trl_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379trl.values = true := by
  decide +kernel
theorem c3379trr_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379trr.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c3379trl c3379trr (by decide +kernel) c3379trl_closed c3379trr_closed
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 12771349297
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8fcc03c4cfdf3c3ff000c3c30fcc0ccc
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00fcc3c0cf3ccc0f30ff8c330ccc3f3
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 14115509297
noncomputable def c3381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33300f1c3c40cc00c0c30f0c30cc
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ffb3fe00fcfc233f43c2cf08c3e
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3381t⟩
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 14115669297
noncomputable def c3382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc3fecff8fc20f0b3c230fb0fdc3c40fd333003030c3c3003c4cfd
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3382t⟩
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  decide +kernel
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 14116469297
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf403310c3303ccc003c73cf0ccfc0f030000c33030cc3c33ff0
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfc03fe0ff08303e300fc0cc20f308cffd0c3f4c3fd0c30833c2
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 2) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 14116629297
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f400f1303f430cc0ffc33ff00f33033f0cfcc0ff30cf0c00030cc0c0f0303f0c333f0
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfcc03f330fc0f3e0c0f83c3e00ff80fc203c0833c2000083cfd03ff4cffd030083fc2
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 2) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 14117109297
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffeffc8c3e0fcb3f23fc83fe
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 14117269297
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe3ffbffeffc8c3e0fcb3f23fc83fe
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 14117909297
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00ffc303e0c3f433f200ff80fcc003c4f030000c330300c330c0fd
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 2) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 14118069297
noncomputable def c3388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b0a80038647c2a3cb6191f0a8003864001edcb6170059b72d85c9c2a000e190007800385c001e3cb6171f058000180000000006000548000180ac1600006000598f2d85c
noncomputable def c3388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b72dbcd03e03cb73540000f2dbbd03e0000f2b61580003cad0000dcb6ef400000032810000db9ca0670ab72d864ac2a3cb6191f0ab72d864ac2adcb61900028003ba5
noncomputable def c3388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682894080100) c3388tll c3388tlr
noncomputable def c3388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x270a80796c2ac2a01e5b0800780796c2000196dde58002e5b799e7c2a01e5b0800065b7382000a0001238b38372dcd585603cb73540f8372dcd58560dcb73540000077796
noncomputable def c3388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ce196e6ade15865b9ab72ce001e6ade1580079ab703e196e6adc0f8000058f8560000163e70ae5b96c2016796e5b09f0ae5b96c2ac2b96e5b080f80079ab7
noncomputable def c3388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119931586) c3388trl c3388trr
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770962545877) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e403ce5b76e5a3cb40018000), (unpackWindows 10 3 5 0x2b0ace157c2a02ce158167003e0003c0028000), c3388t⟩
theorem c3388tll_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tll.values = true := by
  decide +kernel
theorem c3388tlr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tlr.values = true := by
  decide +kernel
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682894080100) c3388tll c3388tlr (by decide +kernel) c3388tll_closed c3388tlr_closed
theorem c3388trl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trl.values = true := by
  decide +kernel
theorem c3388trr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trr.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119931586) c3388trl c3388trr (by decide +kernel) c3388trl_closed c3388trr_closed
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770962545877) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 15395509297
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13333ccc00c3030f0c0c31
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefffbc3ef3f7c0230f83fe
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 15395669297
noncomputable def c3390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30c40f1c3c7ccc00c3c303333031
noncomputable def c3390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fe300bc0230fb3fe
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3390t⟩
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  decide +kernel
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 15395829297
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7ccc00c3c303330c31
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fec00bc0230fb3fe
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 15396629297
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03ff008c3e0ff80f1c3c4ccc00c3c3030c4cfd
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 15396789297
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7ccc00c3c303330c31
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffb03f30ff3fef008c3e0ff8ffe
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 15397109297
noncomputable def c3394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefff83fef0c8c3ecff8cfd03c70f1f330030f0c0ccc30c7cfd
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3394t⟩
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  decide +kernel
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 15397269297
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c7ccc00c3c303330c31
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fef3f7c3230fb3fe
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 15397429297
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefff83fef0c8c3ecff8cfd03c70f1f330030f0c0ccc30c7cfd
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 15397909297
noncomputable def c3397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03ff0c8c3e0ff80f1c3c4ccc00c3c3030c4cfd
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3397t⟩
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  decide +kernel
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 15398069297
noncomputable def c3398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03ff0c8c3e0ff80f1c3c4ccc00c3c3030c4cfd
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3398t⟩
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  decide +kernel
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 16675509297
noncomputable def c3399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c3030f0c3ccc
noncomputable def c3399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefffbc3ef3f4c0230f83fe
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3399t⟩
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tl.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tr.values = true := by
  decide +kernel
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 16675669297
noncomputable def c3400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03f3008c3e0ff80f1c3c4ccc00c3c30c0c4cfd
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3400t⟩
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  decide +kernel
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 16675829297
noncomputable def c3401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec0fcc3ec008c020ffb0f133f4ccc00c3c3003c4002
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3401t⟩
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  decide +kernel
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 16676469297
noncomputable def c3402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4c03d00cf4c33d0f3300331000c0f0300c33000f1
noncomputable def c3402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f0c0f803fe300fc3cc20c30b30c20330b3cc2
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3402t⟩
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 2) c3402tl.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 2) c3402tr.values = true := by
  decide +kernel
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 2) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 16676629297
noncomputable def c3403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0ff300cfc333f0cf0c0fc30000c330303c0c33f30
noncomputable def c3403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd333f43cfd03ff4c0fd0c3303ccc003c430fd
noncomputable def c3403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c3403tll c3403tlr
noncomputable def c3403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0b33c203f083fc203c0b3f02cc0080c02cf00833c2
noncomputable def c3403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00ff8c03f330fc0f3e0c0f8cc3e0f0f8cf3e
noncomputable def c3403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c3403trl c3403trr
noncomputable def c3403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c3403tl c3403tr
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3403t⟩
theorem c3403tll_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403tll.values = true := by
  decide +kernel
theorem c3403tlr_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403tlr.values = true := by
  decide +kernel
theorem c3403tl_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c3403tll c3403tlr (by decide +kernel) c3403tll_closed c3403tlr_closed
theorem c3403trl_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403trl.values = true := by
  decide +kernel
theorem c3403trr_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403trr.values = true := by
  decide +kernel
theorem c3403tr_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c3403trl c3403trr (by decide +kernel) c3403trl_closed c3403trr_closed
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 2) c3403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c3403tl c3403tr (by decide +kernel) c3403tl_closed c3403tr_closed
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 16676789297
noncomputable def c3404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f30f83fecffb0f133f4ccc00c3c3003c4c02
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3404t⟩
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  decide +kernel
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 16677109297
noncomputable def c3405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fec0fcc3230f83fe03c70f100c3c303330cfd
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3405t⟩
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  decide +kernel
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 16677269297
noncomputable def c3406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c7ccc00c3c303333c31
noncomputable def c3406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefff83fe30cbc3230fb3fe
noncomputable def c3406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3406tl c3406tr
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3406t⟩
theorem c3406tl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tl.values = true := by
  decide +kernel
theorem c3406tr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tr.values = true := by
  decide +kernel
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3406tl c3406tr (by decide +kernel) c3406tl_closed c3406tr_closed
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 16677429297
noncomputable def c3407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefff83fef0c8c3ecffbcfdc3c4cfdf330030f0c0ccc03c4c32
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3407t⟩
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  decide +kernel
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 16677909297
noncomputable def c3408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f0ff8c3230fb3fec3c4ccc03c40cc00c3c30c330cfd
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3408t⟩
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  decide +kernel
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 16678389297
noncomputable def c3409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3fe30f83fec0ff0f133f4ccc00c3c3003c4c32
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3409t⟩
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  decide +kernel
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 18019349297
noncomputable def c3410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c3030f0c3ccc
noncomputable def c3410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ffbffe300c3fef3f4c3ef0fb3fe
noncomputable def c3410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3410tl c3410tr
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3410t⟩
theorem c3410tl_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tl.values = true := by
  decide +kernel
theorem c3410tr_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410tr.values = true := by
  decide +kernel
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3410tl c3410tr (by decide +kernel) c3410tl_closed c3410tr_closed
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 18211349297
noncomputable def c3411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03c0fc0030ffb3fec00f0f133f4ccc00c3c3003c4c3e
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3411t⟩
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  decide +kernel
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 18339349297
noncomputable def c3412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7ccc03c70f1003300c00c3030f0c0ccc
noncomputable def c3412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffffe000cc030ffb3fef3f4c3ef0f8ffe
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3412t⟩
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  decide +kernel
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 18531349297
noncomputable def c3413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0ffb3fe300f0f133f4ccc00c3c3003c4c3e
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3413t⟩
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  decide +kernel
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 18659349297
noncomputable def c3414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33c0fcc3e0ffb3fe03c70f100c3c303330cfd
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3414t⟩
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 1) c3414t.values = true := by
  decide +kernel
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 18851349297
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc33f0ccffe0ffb3fefffbcfdc3c4cfdf330030f0c0ccc03c4c3e
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 18979349297
noncomputable def c3416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcff8c3e0ff8c33c3c4ccc03c40cc00c3c30c330cfd
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3416t⟩
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  decide +kernel
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 19171349297
noncomputable def c3417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff8cfdf3f4c3ef3300f100c3c3033330f1
noncomputable def c3417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc0fcc3ffff8c33f0cfc3f
noncomputable def c3417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3417tl c3417tr
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3417t⟩
theorem c3417tl_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tl.values = true := by
  decide +kernel
theorem c3417tr_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417tr.values = true := by
  decide +kernel
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3417tl c3417tr (by decide +kernel) c3417tl_closed c3417tr_closed
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 20515509297
noncomputable def c3418tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f003fc03ff03c3c003f0000c0f0300c3c033f0
noncomputable def c3418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4ffcc003c40ff13cf300fcc3c33003cc0cf303fcc
noncomputable def c3418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3418tll c3418tlr
noncomputable def c3418trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc33fe03ff83ffe03f08303e0cff40ffd0fff403fe
noncomputable def c3418trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03ff003fcc0fff03fcc3ff
noncomputable def c3418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c3418trl c3418trr
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3418t⟩
theorem c3418tll_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tll.values = true := by
  decide +kernel
theorem c3418tlr_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tlr.values = true := by
  decide +kernel
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3418tll c3418tlr (by decide +kernel) c3418tll_closed c3418tlr_closed
theorem c3418trl_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418trl.values = true := by
  decide +kernel
theorem c3418trr_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418trr.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c3418trl c3418trr (by decide +kernel) c3418trl_closed c3418trr_closed
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 2) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 20515669297
noncomputable def c3419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcc3e0ff43c20ff80fd3f300f13fc0030f0c0cf03330cfd
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3419t⟩
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  decide +kernel
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 20515829297
noncomputable def c3420t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe300fc03fd03f08303e0c33000f1000c0f0300c3c030fd
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3420t⟩
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 2) c3420t.values = true := by
  decide +kernel
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 20515989297
noncomputable def c3421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc0f0f0000c0f0300c3c033f0
noncomputable def c3421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff10c3f43fcc3c33033cc3cf30ffcc
noncomputable def c3421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3421tll c3421tlr
noncomputable def c3421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0cff80ffe0fff8303e03ff43ffd03f0803fe
noncomputable def c3421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c3421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c3421trl c3421trr
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3421t⟩
theorem c3421tll_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tll.values = true := by
  decide +kernel
theorem c3421tlr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tlr.values = true := by
  decide +kernel
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3421tll c3421tlr (by decide +kernel) c3421tll_closed c3421tlr_closed
theorem c3421trl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trl.values = true := by
  decide +kernel
theorem c3421trr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trr.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c3421trl c3421trr (by decide +kernel) c3421trl_closed c3421trr_closed
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 20516309297
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc03c4ff0ffc0cccfcc0cf000c3c300cc3cf0
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff30f8f3e0ff4ffd0f083fe
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 20516469297
noncomputable def c3423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d33f43313330fcc03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c3423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ffb03fccfcfc230f8cc23ff40c20f08f3e
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3423t⟩
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  decide +kernel
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 20516629297
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3fec0ff33f0f08c3e3ff40020c08f3e
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 20517109297
noncomputable def c3425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff30f83fd0fc83fe03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3425t⟩
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  decide +kernel
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 20517269297
noncomputable def c3426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcc3e3ff43f20ff8cfd3f300f13fc0030f0c0cf033303fd
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  decide +kernel
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 20517429297
noncomputable def c3427tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f00ffc0f0f0000c0f0300c3c033f0
noncomputable def c3427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff400f10c3f43fcc3c33033cc3cf30ffcc
noncomputable def c3427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3427tll c3427tlr
noncomputable def c3427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33fffc0fff00fcc0ff30ffc3ffe0cff80ffe0c0f80ffd0fff40ff200ff8c03f
noncomputable def c3427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3427tl c3427tr
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3427t⟩
theorem c3427tll_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tll.values = true := by
  decide +kernel
theorem c3427tlr_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tlr.values = true := by
  decide +kernel
theorem c3427tl_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3427tll c3427tlr (by decide +kernel) c3427tll_closed c3427tlr_closed
theorem c3427tr_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427tr.values = true := by
  decide +kernel
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 2) c3427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3427tl c3427tr (by decide +kernel) c3427tl_closed c3427tr_closed
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 20517589297
noncomputable def c3428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3300ff00ffc0fff03c3c033f0000c0f0300c3c0f3f0
noncomputable def c3428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff10c3f43fcc0cf30f3cc03f30ffcc
noncomputable def c3428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c3428tll c3428tlr
noncomputable def c3428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc0ffe0fff8c03f0c0f803fe03ff43ffd03fc833fe
noncomputable def c3428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff03ffccffff3fffc3fff03fc03ff30ffc33ff
noncomputable def c3428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c3428trl c3428trr
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3428t⟩
theorem c3428tll_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tll.values = true := by
  decide +kernel
theorem c3428tlr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tlr.values = true := by
  decide +kernel
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c3428tll c3428tlr (by decide +kernel) c3428tll_closed c3428tlr_closed
theorem c3428trl_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428trl.values = true := by
  decide +kernel
theorem c3428trr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428trr.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c3428trl c3428trr (by decide +kernel) c3428trl_closed c3428trr_closed
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 2) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 20517909297
noncomputable def c3429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc00ff00ffc0f0f0000c0f0300c3c033f0
noncomputable def c3429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400f103fc43fcc3c33033cc3cf30ffcc
noncomputable def c3429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3429tll c3429tlr
noncomputable def c3429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe0cff80ff20cff40ffd0fff4303e
noncomputable def c3429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c3429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3429trl c3429trr
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3429t⟩
theorem c3429tll_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tll.values = true := by
  decide +kernel
theorem c3429tlr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tlr.values = true := by
  decide +kernel
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3429tll c3429tlr (by decide +kernel) c3429tll_closed c3429tlr_closed
theorem c3429trl_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trl.values = true := by
  decide +kernel
theorem c3429trr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429trr.values = true := by
  decide +kernel
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3429trl c3429trr (by decide +kernel) c3429trl_closed c3429trr_closed
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 2) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 20518069297
noncomputable def c3430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f00ffc0f0f0000c0f0300c3c033f0
noncomputable def c3430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400f103fc43fcc3c33033cc3cf30ffcc
noncomputable def c3430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c3430tll c3430tlr
noncomputable def c3430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe0cff80ff20cff40ffd0fff4303e
noncomputable def c3430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c3430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3430trl c3430trr
noncomputable def c3430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3430tl c3430tr
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3430t⟩
theorem c3430tll_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tll.values = true := by
  decide +kernel
theorem c3430tlr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tlr.values = true := by
  decide +kernel
theorem c3430tl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c3430tll c3430tlr (by decide +kernel) c3430tll_closed c3430tlr_closed
theorem c3430trl_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430trl.values = true := by
  decide +kernel
theorem c3430trr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430trr.values = true := by
  decide +kernel
theorem c3430tr_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3430trl c3430trr (by decide +kernel) c3430trl_closed c3430trr_closed
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 2) c3430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3430tl c3430tr (by decide +kernel) c3430tl_closed c3430tr_closed
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 20518229297
noncomputable def c3431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff30f83fd0fc83fe03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3431t⟩
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 1) c3431t.values = true := by
  decide +kernel
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 21795349297
noncomputable def c3432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef0fbcfd30f83fef3c40f133c4ccc00c3c30f330cfd
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3432t⟩
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 1) c3432t.values = true := by
  decide +kernel
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 23075669297
noncomputable def c3433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc230f83fe03c703d00c3c303330cfd
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  decide +kernel
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 23075989297
noncomputable def c3434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3308c3e0ff80f100c3c303330cfd
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  decide +kernel
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 23076469297
noncomputable def c3435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d33f4fcc0cc40f1f3c3ff000c3c30fcc0ccc
noncomputable def c3435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff30f8f3e0308cc23f083fe
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tl.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tr.values = true := by
  decide +kernel
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 23076629297
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff40f13330fcc33f7cf03fc3f3000c3c3033c3ff0
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ffb03fccfcc3e0cf83c20c08cc23f08f3e
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 23077429297
noncomputable def c3437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef0fbcf230f83fef3f40f133f4ccc00c3c30f330cf2
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3437t⟩
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  decide +kernel
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 23077909297
noncomputable def c3438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc000c0f03003fc0f0cc
noncomputable def c3438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8f0f200fc830fd3ff3000f103fc430f2
noncomputable def c3438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3438tll c3438tlr
noncomputable def c3438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0cff83ffe300fc303e03fc83ff23ffc803fe
noncomputable def c3438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c3438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c3438trl c3438trr
noncomputable def c3438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3438tl c3438tr
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3438t⟩
theorem c3438tll_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tll.values = true := by
  decide +kernel
theorem c3438tlr_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tlr.values = true := by
  decide +kernel
theorem c3438tl_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3438tll c3438tlr (by decide +kernel) c3438tll_closed c3438tlr_closed
theorem c3438trl_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438trl.values = true := by
  decide +kernel
theorem c3438trr_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438trr.values = true := by
  decide +kernel
theorem c3438tr_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c3438trl c3438trr (by decide +kernel) c3438trl_closed c3438trr_closed
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 2) c3438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3438tl c3438tr (by decide +kernel) c3438tl_closed c3438tr_closed
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 23078069297
noncomputable def c3439tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff30f3cc0ff30f0cc000c0f0300c33033cc
noncomputable def c3439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c83ffd0c3c833fd03fc430fd00ff40ffd
noncomputable def c3439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3439tll c3439tlr
noncomputable def c3439trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe0cff8fff23cfc80ff20ffc8303e
noncomputable def c3439trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c3439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3439trl c3439trr
noncomputable def c3439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3439tl c3439tr
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3439t⟩
theorem c3439tll_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tll.values = true := by
  decide +kernel
theorem c3439tlr_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tlr.values = true := by
  decide +kernel
theorem c3439tl_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3439tll c3439tlr (by decide +kernel) c3439tll_closed c3439tlr_closed
theorem c3439trl_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439trl.values = true := by
  decide +kernel
theorem c3439trr_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439trr.values = true := by
  decide +kernel
theorem c3439tr_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3439trl c3439trr (by decide +kernel) c3439trl_closed c3439trr_closed
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 2) c3439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3439tl c3439tr (by decide +kernel) c3439tl_closed c3439tr_closed
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 23078229297
noncomputable def c3440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33c8c3e0ff80f100c3c303330cfd
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  decide +kernel
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 24419349297
noncomputable def c3441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3c0ff3fe30f83fe000c0f1c3c700c00c3c303330cfd
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3441t⟩
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  decide +kernel
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 24611349297
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f83fe330c0f100c3c303330cfd
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 24739349297
noncomputable def c3443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f430c3330fccfcc3cf000c3c300cc3ff0
noncomputable def c3443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcfc3c0ff33f030ccc330f8f3e0ff83c3
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tl.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tr.values = true := by
  decide +kernel
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 24931349297
noncomputable def c3444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8fcc03c4cfdf3c3ff000c3c30fcc0ccc
noncomputable def c3444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33f030ccc30ff80030c0cfc3
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3444t⟩
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tl.values = true := by
  decide +kernel
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444tr.values = true := by
  decide +kernel
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 25187349297
noncomputable def c3445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf33ffbc3e0ffbffef3f40f133f4ccc00c3c30f330c3e
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3445t⟩
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  decide +kernel
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 25251349297
noncomputable def c3446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3e0ff8cf33f300f100c3c303330cfd
noncomputable def c3446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0ffc3fc3ffcff
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3446t⟩
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tl.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446tr.values = true := by
  decide +kernel
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 25379349297
noncomputable def c3447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc00f3033cc3cf3030cc000c0f03003fc0f0cc
noncomputable def c3447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff803fe0cff830fd3ff3000f103fc4303e
noncomputable def c3447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c3447tll c3447tlr
noncomputable def c3447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0ffccfff3300fcf3f33c3cc03f30cfcc0ff3
noncomputable def c3447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c3447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c3447trl c3447trr
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3447t⟩
theorem c3447tll_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tll.values = true := by
  decide +kernel
theorem c3447tlr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tlr.values = true := by
  decide +kernel
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c3447tll c3447tlr (by decide +kernel) c3447tll_closed c3447tlr_closed
theorem c3447trl_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447trl.values = true := by
  decide +kernel
theorem c3447trr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447trr.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c3447trl c3447trr (by decide +kernel) c3447trl_closed c3447trr_closed
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 2) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 25507349297
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f83fe33cc0f100c3c303330cfd
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 25571349297
noncomputable def c3449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcccf30fcf03f30f80f133f4ccc00c3c303f303fe
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3449t⟩
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  decide +kernel
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 35349337
noncomputable def c3450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83fe3ff40f133f4c3e3333ff00c33f3000c3c30f3c0fcc
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3450t⟩
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 1) c3450t.values = true := by
  decide +kernel
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1315989357
noncomputable def c3451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff33ccc3f33f0cf030f0c3333ff0f3c03f0fcc0030f0c033003c0c0c
noncomputable def c3451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cffe003ccfe3cf80fe0ff80c233f4ffd0cf43f100f4c3d3cf4c3e
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  decide +kernel
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
