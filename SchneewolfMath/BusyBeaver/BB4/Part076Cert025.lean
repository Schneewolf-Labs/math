import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2428M : Machine 4 := unpackMachine4 85119487
noncomputable def c2428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33303ccc0303003300ccc03c0c030c03cc0000c03c00000000c00033003c300
noncomputable def c2428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c73c313c0c43031cc0c40c3130cf03c3c00cf00c3c300f0303c330f00031
noncomputable def c2428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c2428tll c2428tlr
noncomputable def c2428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33b3cce0333830cecc338ccce00338cc3d003c8f3310ccc73331030f4c0ce
noncomputable def c2428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c33cc0c00c3cc30cfc030cc0c3c03cc00cf003cf00f3303
noncomputable def c2428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c2428trl c2428trr
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3300), c2428t⟩
theorem c2428tll_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tll.values = true := by
  decide +kernel
theorem c2428tlr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tlr.values = true := by
  decide +kernel
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c2428tll c2428tlr (by decide +kernel) c2428tll_closed c2428tlr_closed
theorem c2428trl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428trl.values = true := by
  decide +kernel
theorem c2428trr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428trr.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c2428trl c2428trr (by decide +kernel) c2428trl_closed c2428trr_closed
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 88175487
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc0f0c3cf0f00c00003000cc030c0
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fcf0031c0c7c31
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbf0d0c3730d3c340f2
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 88191487
noncomputable def c2430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3cccf30c00003000cc0303c
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3100c703130c4331
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2430tll c2430tlr
noncomputable def c2430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf2f3c80f2cc34f0dfc370f2
noncomputable def c2430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2430trl c2430trr
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2430t⟩
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tll.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tlr.values = true := by
  decide +kernel
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430trl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430trl.values = true := by
  decide +kernel
theorem c2430trr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430trr.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2430trl c2430trr (by decide +kernel) c2430trl_closed c2430trr_closed
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 88199487
noncomputable def c2431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf0c3cf0f033cc30003c0003000cc0303c
noncomputable def c2431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4c31fcf0031c0c7c31
noncomputable def c2431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2431tll c2431tlr
noncomputable def c2431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce33cbcf203380f2cc34f0dfc370f2
noncomputable def c2431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cf03f338c03f00ff03
noncomputable def c2431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2431trl c2431trr
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2431t⟩
theorem c2431tll_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tll.values = true := by
  decide +kernel
theorem c2431tlr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tlr.values = true := by
  decide +kernel
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2431tll c2431tlr (by decide +kernel) c2431tll_closed c2431tlr_closed
theorem c2431trl_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431trl.values = true := by
  decide +kernel
theorem c2431trr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431trr.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2431trl c2431trr (by decide +kernel) c2431trl_closed c2431trr_closed
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 88215487
noncomputable def c2432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f003cc0f0c3cf003300000300030030c0
noncomputable def c2432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31c0c4c313cf3f3c00c7c31
noncomputable def c2432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2432tll c2432tlr
noncomputable def c2432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf0d03cb0f20c3730dc034c0df034f0d
noncomputable def c2432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c2432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2432trl c2432trr
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2432t⟩
theorem c2432tll_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tll.values = true := by
  decide +kernel
theorem c2432tlr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tlr.values = true := by
  decide +kernel
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2432tll c2432tlr (by decide +kernel) c2432tll_closed c2432tlr_closed
theorem c2432trl_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432trl.values = true := by
  decide +kernel
theorem c2432trr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432trr.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2432trl c2432trr (by decide +kernel) c2432trl_closed c2432trr_closed
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 88223487
noncomputable def c2433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3cccf0f3cc30303c0003000cc00c3c
noncomputable def c2433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d3cc7f310034331c0c4c31f0c7331
noncomputable def c2433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2433tll c2433tlr
noncomputable def c2433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8f0df03430dcc37f0d
noncomputable def c2433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03c338ccef33bc03
noncomputable def c2433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2433trl c2433trr
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2433t⟩
theorem c2433tll_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tll.values = true := by
  decide +kernel
theorem c2433tlr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tlr.values = true := by
  decide +kernel
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2433tll c2433tlr (by decide +kernel) c2433tll_closed c2433tlr_closed
theorem c2433trl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433trl.values = true := by
  decide +kernel
theorem c2433trr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433trr.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2433trl c2433trr (by decide +kernel) c2433trl_closed c2433trr_closed
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 88231487
noncomputable def c2434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333c3cf0c3cc30303cf0f33003c00c000003000f003f00
noncomputable def c2434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0dfcc400dc034331ccc4c3100c7031f0c4f31
noncomputable def c2434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2434tll c2434tlr
noncomputable def c2434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c800e03cb0f233cb03230cbf0dcc34f0d00cbc32
noncomputable def c2434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cccef3380ce303bc0ec338c03
noncomputable def c2434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2434trl c2434trr
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2434t⟩
theorem c2434tll_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tll.values = true := by
  decide +kernel
theorem c2434tlr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tlr.values = true := by
  decide +kernel
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2434tll c2434tlr (by decide +kernel) c2434tll_closed c2434tlr_closed
theorem c2434trl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434trl.values = true := by
  decide +kernel
theorem c2434trr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434trr.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2434trl c2434trr (by decide +kernel) c2434trl_closed c2434trr_closed
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 88239487
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x313c0c7ccc00c0f03c3c00c03c30000003c000f3003c0c0
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0cf0030300cfc03003c830ce3f0c4f33100c343cce
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 88255487
noncomputable def c2436tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf30303c30f30c00003000cc00cc0
noncomputable def c2436tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc70313cf3f3c00c4c31
noncomputable def c2436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2436tll c2436tlr
noncomputable def c2436trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbf3d0cf733d3cf40f2
noncomputable def c2436trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2436trl c2436trr
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2436t⟩
theorem c2436tll_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tll.values = true := by
  decide +kernel
theorem c2436tlr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tlr.values = true := by
  decide +kernel
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2436tll c2436tlr (by decide +kernel) c2436tll_closed c2436tlr_closed
theorem c2436trl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436trl.values = true := by
  decide +kernel
theorem c2436trr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436trr.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2436trl c2436trr (by decide +kernel) c2436trl_closed c2436trr_closed
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 88271487
noncomputable def c2437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3cccf30c00003000cc0303c
noncomputable def c2437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3100c703130c4331
noncomputable def c2437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2437tll c2437tlr
noncomputable def c2437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf2f3c80f2ccf4f3dfcf70f2
noncomputable def c2437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2437trl c2437trr
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2437t⟩
theorem c2437tll_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tll.values = true := by
  decide +kernel
theorem c2437tlr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tlr.values = true := by
  decide +kernel
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2437tll c2437tlr (by decide +kernel) c2437tll_closed c2437tlr_closed
theorem c2437trl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437trl.values = true := by
  decide +kernel
theorem c2437trr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437trr.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2437trl c2437trr (by decide +kernel) c2437trl_closed c2437trr_closed
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 88279487
noncomputable def c2438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3cccf30c00003000cc0303c
noncomputable def c2438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3100c703130c4331
noncomputable def c2438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2438tll c2438tlr
noncomputable def c2438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf2f3c80f2ccf4f3dfcf70f2
noncomputable def c2438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2438trl c2438trr
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2438t⟩
theorem c2438tll_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tll.values = true := by
  decide +kernel
theorem c2438tlr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tlr.values = true := by
  decide +kernel
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2438tll c2438tlr (by decide +kernel) c2438tll_closed c2438tlr_closed
theorem c2438trl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438trl.values = true := by
  decide +kernel
theorem c2438trr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438trr.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2438trl c2438trr (by decide +kernel) c2438trl_closed c2438trr_closed
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 88295487
noncomputable def c2439tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10f900026d493642aa9b50ed40aaa7c43b50aaa9f124d900026d400015544400003800269400000000400ed4000010093500000400003aa22694
noncomputable def c2439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76aaaaaa16c9a2aaab240768002aa16c9a000aa85f268002aa10000a888a040000aaa89d9364aaa9b510f92aaa6d400000008a040002aaa89d
noncomputable def c2439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166363240148) c2439tll c2439tlr
noncomputable def c2439trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d555536936555554d80038055536936401554d90f900555366a1eaaaab2400000453826a1e2aaab25b26aaaaac97c9aaaaab240004445382
noncomputable def c2439trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f26d55592b6a1f55564adf26805592b6a1e01564adb26d55592b7c9a000102c076d55140b3b5155554f8076800040b6c9a000102db26805592b
noncomputable def c2439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1166441534774) c2439trl c2439trr
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140649728713) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaaa0156aa8aaaa1554a8880010000), (unpackWindows 9 3 5 0x21f29364d43df26b64d01da76a00038000), c2439t⟩
theorem c2439tll_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tll.values = true := by
  decide +kernel
theorem c2439tlr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tlr.values = true := by
  decide +kernel
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166363240148) c2439tll c2439tlr (by decide +kernel) c2439tll_closed c2439tlr_closed
theorem c2439trl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trl.values = true := by
  decide +kernel
theorem c2439trr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trr.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1166441534774) c2439trl c2439trr (by decide +kernel) c2439trl_closed c2439trr_closed
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140649728713) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 88311487
noncomputable def c2440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3cccf30c00003000cc0303c
noncomputable def c2440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c3100c703130c4331
noncomputable def c2440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2440tll c2440tlr
noncomputable def c2440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf2f3c80f2ccf4f3dfcf70f2
noncomputable def c2440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2440trl c2440trr
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2440t⟩
theorem c2440tll_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tll.values = true := by
  decide +kernel
theorem c2440tlr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tlr.values = true := by
  decide +kernel
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2440tll c2440tlr (by decide +kernel) c2440tll_closed c2440tlr_closed
theorem c2440trl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440trl.values = true := by
  decide +kernel
theorem c2440trr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440trr.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2440trl c2440trr (by decide +kernel) c2440trl_closed c2440trr_closed
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 88319487
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0033c30cf3c33c300f3c03c00000c000f0000303c
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf4f33100cf4c33d00cc433310c0c730313c0c73331
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3380cce3333bcccef033830ce033c800ce3033b30ce
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc30330c3cc3cf30f30c3cc00cf0030c30cf0c3
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 91375487
noncomputable def c2442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0c3cf0f3cc0c300cc0c0f3f00cc00f00f000000c000c000c000c0
noncomputable def c2442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330df03430dc037f310034c0dccc7c310cc7031fcf003130c4f31
noncomputable def c2442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2442tll c2442tlr
noncomputable def c2442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ef3c800ec3cbf3203c8cf2cccbc320ccb032fc3403230c8f32
noncomputable def c2442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0ccc3f00fcce300cf03c33bf0e033b30ef03830e3c38cce
noncomputable def c2442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2442trl c2442trr
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2442t⟩
theorem c2442tll_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tll.values = true := by
  decide +kernel
theorem c2442tlr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tlr.values = true := by
  decide +kernel
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2442tll c2442tlr (by decide +kernel) c2442tll_closed c2442tlr_closed
theorem c2442trl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trl.values = true := by
  decide +kernel
theorem c2442trr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442trr.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2442trl c2442trr (by decide +kernel) c2442trl_closed c2442trr_closed
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 91391487
noncomputable def c2443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c2443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c34c0df03730d0034f31fcc4c3100c7031f0c700d
noncomputable def c2443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2443tll c2443tlr
noncomputable def c2443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c2443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2443trl c2443trr
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2443t⟩
theorem c2443tll_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tll.values = true := by
  decide +kernel
theorem c2443tlr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tlr.values = true := by
  decide +kernel
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2443tll c2443tlr (by decide +kernel) c2443tll_closed c2443tlr_closed
theorem c2443trl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443trl.values = true := by
  decide +kernel
theorem c2443trr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443trr.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2443trl c2443trr (by decide +kernel) c2443trl_closed c2443trr_closed
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 91399487
noncomputable def c2444tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc00f00fc03c0000030003000300
noncomputable def c2444tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3c3c0cf303c3303cc000f0c3c
noncomputable def c2444tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12480) c2444tlll c2444tllr
noncomputable def c2444tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4331ccc4c31fcf0031c0c7c31
noncomputable def c2444tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3730d3c37c0d003700d303430d
noncomputable def c2444tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2444tlrl c2444tlrr
noncomputable def c2444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2444tll c2444tlr
noncomputable def c2444trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f32fcc8332c0c8c32f0cb332
noncomputable def c2444trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3bc0e0c3b00e33cbcf20038c0e
noncomputable def c2444trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2444trll c2444trlr
noncomputable def c2444trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cccefc380cec33bcce
noncomputable def c2444trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c2444trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2444trrl c2444trrr
noncomputable def c2444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2444trl c2444trr
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2444t⟩
theorem c2444tlll_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlll.values = true := by
  decide +kernel
theorem c2444tllr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tllr.values = true := by
  decide +kernel
theorem c2444tll_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12480) c2444tlll c2444tllr (by decide +kernel) c2444tlll_closed c2444tllr_closed
theorem c2444tlrl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlrl.values = true := by
  decide +kernel
theorem c2444tlrr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlrr.values = true := by
  decide +kernel
theorem c2444tlr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2444tlrl c2444tlrr (by decide +kernel) c2444tlrl_closed c2444tlrr_closed
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2444tll c2444tlr (by decide +kernel) c2444tll_closed c2444tlr_closed
theorem c2444trll_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trll.values = true := by
  decide +kernel
theorem c2444trlr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trlr.values = true := by
  decide +kernel
theorem c2444trl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2444trll c2444trlr (by decide +kernel) c2444trll_closed c2444trlr_closed
theorem c2444trrl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trrl.values = true := by
  decide +kernel
theorem c2444trrr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trrr.values = true := by
  decide +kernel
theorem c2444trr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2444trrl c2444trrr (by decide +kernel) c2444trrl_closed c2444trrr_closed
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2444trl c2444trr (by decide +kernel) c2444trl_closed c2444trr_closed
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 91415487
noncomputable def c2445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c30f3c3c00f0cc0f30303cfc033003c00c000003000f0030c0
noncomputable def c2445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0df03700d303430dfcc7c313cc7031fcf003130c400d
noncomputable def c2445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2445tll c2445tlr
noncomputable def c2445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e003b00e33c80f2c3cbcf23cc8332ccc8c3200cb032f0cbf32
noncomputable def c2445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2445trl c2445trr
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2445t⟩
theorem c2445tll_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tll.values = true := by
  decide +kernel
theorem c2445tlr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tlr.values = true := by
  decide +kernel
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2445tll c2445tlr (by decide +kernel) c2445tll_closed c2445tlr_closed
theorem c2445trl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trl.values = true := by
  decide +kernel
theorem c2445trr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445trr.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2445trl c2445trr (by decide +kernel) c2445trl_closed c2445trr_closed
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 91423487
noncomputable def c2446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c34c0df03730d0034f31fcc4c3100c7031f0c700d
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2446tll c2446tlr
noncomputable def c2446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c2446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2446t⟩
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tll.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tlr.values = true := by
  decide +kernel
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446trl.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446trr.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 91439487
noncomputable def c2447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4f031f3300303c0f0f3c3000cc000c0000003c000f3003c0c0
noncomputable def c2447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033cc0c3cce0000cf003003c8030e3ccc40c0d030c830ce
noncomputable def c2447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c2447tl c2447tr
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2447t⟩
theorem c2447tl_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tl.values = true := by
  decide +kernel
theorem c2447tr_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447tr.values = true := by
  decide +kernel
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 2) c2447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c2447tl c2447tr (by decide +kernel) c2447tl_closed c2447tr_closed
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 91471487
noncomputable def c2448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c2448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f4f31fcc4c3100c7031f0c703d
noncomputable def c2448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2448tll c2448tlr
noncomputable def c2448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c2448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2448trl c2448trr
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2448t⟩
theorem c2448tll_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tll.values = true := by
  decide +kernel
theorem c2448tlr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tlr.values = true := by
  decide +kernel
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2448tll c2448tlr (by decide +kernel) c2448tll_closed c2448tlr_closed
theorem c2448trl_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448trl.values = true := by
  decide +kernel
theorem c2448trr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448trr.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2448trl c2448trr (by decide +kernel) c2448trl_closed c2448trr_closed
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 91479487
noncomputable def c2449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c2449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f4f31fcc4c3100c7031f0c703d
noncomputable def c2449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2449tll c2449tlr
noncomputable def c2449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c2449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2449trl c2449trr
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tll_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tll.values = true := by
  decide +kernel
theorem c2449tlr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tlr.values = true := by
  decide +kernel
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2449tll c2449tlr (by decide +kernel) c2449tll_closed c2449tlr_closed
theorem c2449trl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trl.values = true := by
  decide +kernel
theorem c2449trr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449trr.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2449trl c2449trr (by decide +kernel) c2449trl_closed c2449trr_closed
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 91511487
noncomputable def c2450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf0f333cc0f0cc0f300c3cfc033003c00c000003000f0030c0
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d0cf4c3df0f733d00f4f31fcc4c3100c7031f0c703d
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2450tll c2450tlr
noncomputable def c2450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c2450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380cec338f0e0c3b30efc3bcce
noncomputable def c2450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2450trl c2450trr
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2450t⟩
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tll.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tlr.values = true := by
  decide +kernel
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450trl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trl.values = true := by
  decide +kernel
theorem c2450trr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450trr.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2450trl c2450trr (by decide +kernel) c2450trl_closed c2450trr_closed
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 2654567487
noncomputable def c2451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf0cfcf0f333c3cf30c0c0f330000030000300c3c
noncomputable def c2451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103c8f31fcc40f1f0c433100c703130c7331
noncomputable def c2451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2451tll c2451tlr
noncomputable def c2451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce300c0cec338ccecfc8ff233cbcf20fcbff2
noncomputable def c2451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffc0ccc30c0f3033c0fcc3
noncomputable def c2451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2451trl c2451trr
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451tll_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tll.values = true := by
  decide +kernel
theorem c2451tlr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tlr.values = true := by
  decide +kernel
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2451tll c2451tlr (by decide +kernel) c2451tll_closed c2451tlr_closed
theorem c2451trl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trl.values = true := by
  decide +kernel
theorem c2451trr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451trr.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2451trl c2451trr (by decide +kernel) c2451trl_closed c2451trr_closed
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 3934567487
noncomputable def c2452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc0f0c3cf0f00c00003000cc030c0
noncomputable def c2452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4c31fcf0031c0c7c31
noncomputable def c2452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2452tll c2452tlr
noncomputable def c2452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce300c0cec3c8cf2f3cb0ce
noncomputable def c2452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3ccc3cc0cf03fc0fcc3
noncomputable def c2452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2452trl c2452trr
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2452t⟩
theorem c2452tll_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tll.values = true := by
  decide +kernel
theorem c2452tlr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tlr.values = true := by
  decide +kernel
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2452tll c2452tlr (by decide +kernel) c2452tll_closed c2452tlr_closed
theorem c2452trl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452trl.values = true := by
  decide +kernel
theorem c2452trr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452trr.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2452trl c2452trr (by decide +kernel) c2452trl_closed c2452trr_closed
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 7774567487
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7ccc00c0f03c3cf3003c30000003c00003003c0c0
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c30ce3f0c4f331003c83cce
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 9054567487
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4303c0f0f00031f0c03c0c000003c000f3003ccc0
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c30ce3f0c4f331003c83cce
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 15454567487
noncomputable def c2455tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x86d875b62000000000000085010074de0002db620001d378b6cb6d88000000800275b620001d330b6d87536c00000709d6d84dd000001c000009314000000000000080001d3300000002000074cc00009d4db000001d875b61374
noncomputable def c2455tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d331100b6cb6e0474cc45b2db2db810001d300b6d875e400074db2db61d791d331100000b6e0400005cb6d875b394cc4d50002db2d8400074c000009d3100000009d6d87484000001875b61d2100001700009d6ce5331354b6cb6cb61
noncomputable def c2455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1382945109573634825) c2455tll c2455tlr
noncomputable def c2455trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x9d6e0200c000001875b808031d33136cb6cb8158000000009d6e05e0000006d875b817800001cb6d874e4e1d331300000b815801d330b6cb6e04600000075b61d1c0801d330000b6e04600000700009d393874cc4c02db2e056
noncomputable def c2455trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x74cc4c02db615771d33136cb6d855dc00074c009d6cc630001d36d875b318c74cc4c0000095770001d36cb6e078cc01d330000b8114f00000000274e5c7c000001b61d3971f0001d300b6e078cc01d330b6cb8114f
noncomputable def c2455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 128367982545931) c2455trl c2455trr
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2180866) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x2db61d00009d6d875b00275b2db2db0002db61d6d809d6d86cb6d800b6d86cb6cb00b6cb00000b000002000000), (unpackWindows 5 4 6 0x1d33130001d30074cc000007000000), c2455t⟩
theorem c2455tll_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455tll.values = true := by
  decide +kernel
theorem c2455tlr_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455tlr.values = true := by
  decide +kernel
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1382945109573634825) c2455tll c2455tlr (by decide +kernel) c2455tll_closed c2455tlr_closed
theorem c2455trl_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455trl.values = true := by
  decide +kernel
theorem c2455trr_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455trr.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 128367982545931) c2455trl c2455trr (by decide +kernel) c2455trl_closed c2455trr_closed
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 3) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2180866) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 16734567487
noncomputable def c2456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc0f0c3cf0f00c00003000cc030c0
noncomputable def c2456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc4c31fcf0031c0c7c31
noncomputable def c2456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2456tll c2456tlr
noncomputable def c2456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce300c0cec3c8cf2f3cb0ce
noncomputable def c2456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc3cc0cf03fc0fcc3
noncomputable def c2456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2456trl c2456trr
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2456t⟩
theorem c2456tll_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tll.values = true := by
  decide +kernel
theorem c2456tlr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tlr.values = true := by
  decide +kernel
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2456tll c2456tlr (by decide +kernel) c2456tll_closed c2456tlr_closed
theorem c2456trl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trl.values = true := by
  decide +kernel
theorem c2456trr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456trr.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2456trl c2456trr (by decide +kernel) c2456trl_closed c2456trr_closed
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 20574567487
noncomputable def c2457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10db0055828000e0009a50003a9e26943b6c01560a24d4000010000000000400ed4000010043500000400000554f100
noncomputable def c2457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43500009b50ed40aaacbc3b510aab2f24db5615828466c01560a0edb5615828436d58560a119b5615828
noncomputable def c2457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532688877608) c2457tlll c2457tllr
noncomputable def c2457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29e228193510ac1b5119942b06d400000008a051990ab06d446640009b510d40ab06d493502ac1b510d442b06d4
noncomputable def c2457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a1b0ac2b65a8c8ab0ad901db0ac2b65a868ab0ad96a1a000aa873268002aa101da2ac2b673268ab0ad9
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809612449) c2457tlrl c2457tlrr
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530809489108) c2457tll c2457tlr
noncomputable def c2457trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d615536435001554da4d40055536466401554d800380555366a330ac2b6400000453820000f114e08ed40055536
noncomputable def c2457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a1a000102e4d4561556601da000102ced45615566435158554da4d45615536466558554d90d45615566
noncomputable def c2457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019071255862) c2457trll c2457trlr
noncomputable def c2457trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a1b0aaac8f3268aaab2301db0aaac8c0768aaab2301db553d02c0000aaa79f00010aa9e7da868aaab23
noncomputable def c2457trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a330aaad2f326d6154436a322aaad2f32680554436a3201564ada8cd61592b6a1a015510da86d615443
noncomputable def c2457trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3515097983779) c2457trrl c2457trrr
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3515028079627) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3515098008281) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0a805585602ac2aa7c2aa1554a7880010000), (unpackWindows 10 3 5 0x1a8ca332cc9ad434076c9a8435076a00038000), c2457t⟩
theorem c2457tlll_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlll.values = true := by
  decide +kernel
theorem c2457tllr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tllr.values = true := by
  decide +kernel
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532688877608) c2457tlll c2457tllr (by decide +kernel) c2457tlll_closed c2457tllr_closed
theorem c2457tlrl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlrl.values = true := by
  decide +kernel
theorem c2457tlrr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlrr.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809612449) c2457tlrl c2457tlrr (by decide +kernel) c2457tlrl_closed c2457tlrr_closed
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530809489108) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trll_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trll.values = true := by
  decide +kernel
theorem c2457trlr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trlr.values = true := by
  decide +kernel
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019071255862) c2457trll c2457trlr (by decide +kernel) c2457trll_closed c2457trlr_closed
theorem c2457trrl_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trrl.values = true := by
  decide +kernel
theorem c2457trrr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trrr.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3515097983779) c2457trrl c2457trrr (by decide +kernel) c2457trrl_closed c2457trrr_closed
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3515028079627) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 2) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3515098008281) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 5236967487
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4c3fc000c70031cc0f003fc00003c0000c0f303fc
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf3c00cc00f0c33f30fec03c8c0f20c3fb0003
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 11636967487
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4f0310c0f03c3c00ff3c300f0303cc0000003c00000c03ccc0
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3f00cf30300c3c3cfe3c00c00f23f0c4f3310c3f80c03
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 14196967487
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc433fc3cff3f3fc3c0f3f03c00003c0000c0f003fc
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff0030c3fcf0ff3c3fbf0fefc0c400f20c3f8f003
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 18036967487
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c7f3fc000c4f03100ff033fc00003c0000c0f0f3fc
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0ff3c00ff0030c3f8f0fefc3f8f03f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 20596967487
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc00f20c3f8f00300ff0003100003c0000c0f0f031
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 2) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 24436967487
noncomputable def c2463t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03ff0c3f8f00303f0c00313c0c4303c00003c00000ff000f2
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2463t⟩
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463t.values = true := by
  decide +kernel
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 120183487
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c00c00cd00f3400f2000c4f03100003c0000c0f0000d
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 120215487
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4303c0f0f0003103c03cf0000003c000f3003c3c0
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030f3f8f0033f00c00f23f0c4ff3100f3430fe
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 120231487
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c4fc310f0f033c00c0f000310fc003c00f3c00300000003c000f3003c3c0
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc033fc0c3cfe003c830fe3c00c0032030c80f0d000340c0d00f340f32
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 120263487
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f03dfc0f430fd000c4f03100003c0000c0f3f031
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c3f8f0fefc3fbf3fd00ff433fd3cff400f2
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 2) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 120271487
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00300ff400f20c3f8003100003c0000c0f0f031
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 3963367487
noncomputable def c2469tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x373d8b2b9d400000008a0773dae2b9d4000e2cae710f3dae2b9d43cf62cae750f3d80029bcdcf6000a6f3734000010000000000400ed40000100000e0009a50003ae2b9c4
noncomputable def c2469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdcec2caeb18003c5715ce3cecb8aeb1b73b2e2bac63cec2caeb180002e2b89e00002cae27800045713829ee6000b2840000045382000195c4e0800380595b6
noncomputable def c2469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809612961) c2469tll c2469tlr
noncomputable def c2469trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27b9e575dda3cec0009f9a7b9c575dda9ee6013f768079c575dda01e795d7768f3d80595cedcf60165738f3de5715cedcf715c5738003e5715cedcf795c5738079804fdda
noncomputable def c2469trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e60166cbe7b98059b2f9ee715c6cbc079e571b2f9ee795c6cbc076800040b9ee6000102c0798b2b8ee01e6b8ae3ba7b9ae2b8ee9ee62cae3b8079c571b2f
noncomputable def c2469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3795408922598) c2469trl c2469trr
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047373747662) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1672b8c5711656b8ac0010000), (unpackWindows 7 3 5 0x1b9ecf3dcf7301e603b40038000), c2469t⟩
theorem c2469tll_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tll.values = true := by
  decide +kernel
theorem c2469tlr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tlr.values = true := by
  decide +kernel
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809612961) c2469tll c2469tlr (by decide +kernel) c2469tll_closed c2469tlr_closed
theorem c2469trl_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469trl.values = true := by
  decide +kernel
theorem c2469trr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469trr.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3795408922598) c2469trl c2469trr (by decide +kernel) c2469trl_closed c2469trr_closed
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047373747662) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 14203367487
noncomputable def c2470tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c662aae370f1980026d49c660009b50f198aab8dc000e0009a500038aab8bc00000000400ed400001009b500000400003aeeb8bc
noncomputable def c2470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eeb79e000155bce080005d6f38200002aade7a3368002aa19c66bbae370000000228101da000aa840000045382
noncomputable def c2470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037686454492) c2470tll c2470tlr
noncomputable def c2470trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce22aaef38f19dd775c69c6775dd7180788aabbce3c6755dd71a719d5775c63c6601556da71980555b6000f55dd718003dd775c6
noncomputable def c2470trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2338dd779af01e355de6be338d5779af01e375de6bc07880559af8ce2bbaef38076800040b8cda000102e33880559af
noncomputable def c2470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32395672526) c2470trl c2470trr
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939873718) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175deabb80555dd62aac0010000), (unpackWindows 8 3 5 0x9c6678ce33880f18cda03b40038000), c2470t⟩
theorem c2470tll_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tll.values = true := by
  decide +kernel
theorem c2470tlr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tlr.values = true := by
  decide +kernel
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037686454492) c2470tll c2470tlr (by decide +kernel) c2470tll_closed c2470tlr_closed
theorem c2470trl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trl.values = true := by
  decide +kernel
theorem c2470trr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470trr.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32395672526) c2470trl c2470trr (by decide +kernel) c2470trl_closed c2470trr_closed
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939873718) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 16763367487
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f8f0fe003c80ff2fc0f83ffc000c4303c00003c0000cff0f031
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffffffff8f0033c3fc0ffe0fff8f3fe00ff833fefcff8fffe
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 2) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 7806567487
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c4303c0f0f0003103c03cf0000003c000f3003c3c0
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3c00cfc033fc0c30fe3f0c4ff31003c83cfe
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 2) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 16766567487
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff003c830fe3c00c003100003c0000c0f0f031
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 20606567487
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03103cc7c3fcf3ff000310c0f03f3c00003c00003f03c0fc
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ff00fff33ff3cf0cffc3033c830fe3c00f303f
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 193775487
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc03c3cb03203c8cf20034031c0c4c3c0000c00f0f300d
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 193815487
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c00c00f20c00cc032f0034300df00c8000d0c0f000313c00000000c0033000000f0c00d
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 213023487
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3f003300c3c0c033000000c00f000f00
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d30c7c310034031ccf0f3cfcf3031
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cb032f03430dcc37332
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00ff03330cccecc380cec33bcce
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 216223487
noncomputable def c2478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f0f0f3cfcf0cc00000c003c00c3c
noncomputable def c2478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc400dc03733130c7c310cc4f31
noncomputable def c2478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2478tll c2478tlr
noncomputable def c2478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2ccc80f2c3cbf0d0c3730d3c37032
noncomputable def c2478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f33bc03fc0f0cec03b30e0338cce
noncomputable def c2478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2478trl c2478trr
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tll_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tll.values = true := by
  decide +kernel
theorem c2478tlr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tlr.values = true := by
  decide +kernel
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2478tll c2478tlr (by decide +kernel) c2478tll_closed c2478tlr_closed
theorem c2478trl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trl.values = true := by
  decide +kernel
theorem c2478trr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478trr.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2478trl c2478trr (by decide +kernel) c2478trl_closed c2478trr_closed
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 219423487
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf003130f3c3c3cf3f003303c000000c003c03cc0
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032cc34f0dfc34c0df03400d30c7c31c03430d
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc03fc380ce0c3b30e3c3b0ce
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 248223487
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d00f340f313cfc4fff10fcf000310000330000c0f0f031
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c33ff0fcffe0fff8f003f03f830fef00c800f2033cbc3fe
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 213031487
noncomputable def c2481tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3cfc00cc000f0300cc00c000003000f000f00
noncomputable def c2481tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df0c400dc034031c0c4f3c0cf333cfcf0c31
noncomputable def c2481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2481tll c2481tlr
noncomputable def c2481trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3cbc32cccb032cc3403230c80f2
noncomputable def c2481trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cccef3380cef03b30ec338c03
noncomputable def c2481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2481trl c2481trr
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2481t⟩
theorem c2481tll_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tll.values = true := by
  decide +kernel
theorem c2481tlr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tlr.values = true := by
  decide +kernel
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2481tll c2481tlr (by decide +kernel) c2481tll_closed c2481tlr_closed
theorem c2481trl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481trl.values = true := by
  decide +kernel
theorem c2481trr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481trr.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2481trl c2481trr (by decide +kernel) c2481trl_closed c2481trr_closed
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 216231487
noncomputable def c2482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c00c4c3cf0f0f3c3c03f000000c00f000cc0
noncomputable def c2482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dccc4f3130c7c310cc7f31
noncomputable def c2482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2482tll c2482tlr
noncomputable def c2482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb33203cb0f2c0c8c323c37f0d00cbc32
noncomputable def c2482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cccef33bc03cc380cec038c0ef03b0ce
noncomputable def c2482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2482trl c2482trr
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2482t⟩
theorem c2482tll_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tll.values = true := by
  decide +kernel
theorem c2482tlr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tlr.values = true := by
  decide +kernel
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2482tll c2482tlr (by decide +kernel) c2482tll_closed c2482tlr_closed
theorem c2482trl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482trl.values = true := by
  decide +kernel
theorem c2482trr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482trr.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2482trl c2482trr (by decide +kernel) c2482trl_closed c2482trr_closed
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 248231487
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3000c303fc000cc033300fc0003c00000003000cc0033c00
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0df3034000df0034f00d0f0f33c3cfc300303ccc0f00031
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc323f0cbc0323c0c80c3200337c0cd00c37c30d3cc340032
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033cc0c3c3ecf0f8f003f03c8303ef0cc8f332003cb303e
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 193839487
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0c400dc037c3c0000c0030f0031
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fcf203cb0f233c8003
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
