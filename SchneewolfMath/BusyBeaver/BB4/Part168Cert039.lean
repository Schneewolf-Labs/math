import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2334M : Machine 4 := unpackMachine4 1033317217
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c338ccef338c0e003700d30c80ce
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 9333217
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec338c0e0034c32f03b0f133c703100c303003c7cf1
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 393357217
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc03370c0d003c7000dc0c34c031330c40c30000c030300f0c0c331
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30330f38c0033300c3c0e3033b30f2cf0cb33320c038ccce
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 457357217
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f10034c3100c0031c0c40f1
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f0cef0c8c0e0338cce
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 8265357217
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0ce3000c3003c00373032000c0c031003c4300e
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 21065357217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c003f0c338300e30338c0033003403f1c0034c031000c000f0003c73032
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 2) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 8393357217
noncomputable def c2340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc0fcf0ccfc0f3f0cf0c33f30000c33030030c0f0f0
noncomputable def c2340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccdc30370f0d3033400f1300c4cc3133cc7000d
noncomputable def c2340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2340tll c2340tlr
noncomputable def c2340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b3f32ccfcb3ff20ff3730320cf370fcd33f373c32
noncomputable def c2340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cccccf330fcccc03330338ccce33f38cc33
noncomputable def c2340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2340trl c2340trr
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340tll_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tll.values = true := by
  decide +kernel
theorem c2340tlr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tlr.values = true := by
  decide +kernel
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2340tll c2340tlr (by decide +kernel) c2340tll_closed c2340tlr_closed
theorem c2340trl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340trl.values = true := by
  decide +kernel
theorem c2340trr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340trr.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2340trl c2340trr (by decide +kernel) c2340trl_closed c2340trr_closed
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 21193357217
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0d30034c30d00fc4c031003c7000d033c0ff303c3c0f030000c330303ccc0fcf0
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0f0ccc0330c0cc33330c338300e3033833cd0c3343ccdcc0c83cce
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 1033357237
noncomputable def c2342tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c0ccf0cc3c000f00c3c00cf003cc00330c0cc00c30000c30030c30c30f30
noncomputable def c2342tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0c00333030c33030030c03c30c00c03030000ccf3c003f0c00330c0c
noncomputable def c2342tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2342tlll c2342tllr
noncomputable def c2342tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f1303c4cf31330c4c331003c70ccc3333330cc3033030cc03330c031
noncomputable def c2342tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00dc3037000d03fc70ff130034c3f10cfc403f1c33c4ccf1c0fc733f1
noncomputable def c2342tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2342tlrl c2342tlrr
noncomputable def c2342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c2342tll c2342tlr
noncomputable def c2342trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd33334c0cdc333403cdf3c370f0d33c34c30df3037030df0c3700cd
noncomputable def c2342trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e0fc3b3c0ecc0383c0e0cc3b3cf2ccfcb3f32cf0cb3332cc3c8300e
noncomputable def c2342trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2342trll c2342trlr
noncomputable def c2342trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0330c0cc33ce3f338c3ce33f38ccce0f33b30ce3033830ce3c33b3cce
noncomputable def c2342trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33ccccc0f3333cccfc3330ccc3c333c0cccc33cf0cc3333
noncomputable def c2342trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c2342trrl c2342trrr
noncomputable def c2342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2342trl c2342trr
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c2342t⟩
theorem c2342tlll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlll.values = true := by
  decide +kernel
theorem c2342tllr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tllr.values = true := by
  decide +kernel
theorem c2342tll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2342tlll c2342tllr (by decide +kernel) c2342tlll_closed c2342tllr_closed
theorem c2342tlrl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlrl.values = true := by
  decide +kernel
theorem c2342tlrr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlrr.values = true := by
  decide +kernel
theorem c2342tlr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2342tlrl c2342tlrr (by decide +kernel) c2342tlrl_closed c2342tlrr_closed
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c2342tll c2342tlr (by decide +kernel) c2342tll_closed c2342tlr_closed
theorem c2342trll_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trll.values = true := by
  decide +kernel
theorem c2342trlr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trlr.values = true := by
  decide +kernel
theorem c2342trl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2342trll c2342trlr (by decide +kernel) c2342trll_closed c2342trlr_closed
theorem c2342trrl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trrl.values = true := by
  decide +kernel
theorem c2342trrr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trrr.values = true := by
  decide +kernel
theorem c2342trr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c2342trrl c2342trrr (by decide +kernel) c2342trrl_closed c2342trrr_closed
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2342trl c2342trr (by decide +kernel) c2342trl_closed c2342trr_closed
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 1033357257
noncomputable def c2343tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3100330c031330c40cf0000c000f00c3c03cf0
noncomputable def c2343tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0dc3034cc0dc3c34c00d00fc4000dc00340c0d
noncomputable def c2343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2343tll c2343tlr
noncomputable def c2343trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0c0383c0e3033b3f32c0f373032cf0cb33f2
noncomputable def c2343trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc0330f338cfce000cc3033
noncomputable def c2343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2343trl c2343trr
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2343t⟩
theorem c2343tll_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tll.values = true := by
  decide +kernel
theorem c2343tlr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tlr.values = true := by
  decide +kernel
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2343tll c2343tlr (by decide +kernel) c2343tll_closed c2343tlr_closed
theorem c2343trl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trl.values = true := by
  decide +kernel
theorem c2343trr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343trr.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2343trl c2343trr (by decide +kernel) c2343trl_closed c2343trr_closed
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 1033357277
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf31003c4cc31300c40c3103cc43cf00033030f0000c000f0033c00031
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f343032c3c34cf0d00f370c0d33034c00d00037000d030340f0d
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2344tll c2344tlr
noncomputable def c2344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ce0c3383c0e0c0380c0e0033833f2ccfc83f320f0cb3c32cfcc8000e
noncomputable def c2344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33030cccc330f0cc0033300cc0fce333383cce33f383033
noncomputable def c2344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2344trl c2344trr
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344trl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trl.values = true := by
  decide +kernel
theorem c2344trr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344trr.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2344trl c2344trr (by decide +kernel) c2344trl_closed c2344trr_closed
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1033357337
noncomputable def c2345tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0cc3c00cf00f3c33330000c003300ccc030f0
noncomputable def c2345tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031303300ccc33330cc31
noncomputable def c2345tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c2345tlll c2345tllr
noncomputable def c2345tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d300370c0d33034c3f1033c4ccf100fc7000d
noncomputable def c2345tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f34cccd00f340ccdc3c34cf0dc03370ccd
noncomputable def c2345tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2345tlrl c2345tlrr
noncomputable def c2345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2345tll c2345tlr
noncomputable def c2345trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300ecf3cb33f20c03b3f32cc0cb3c32ccccb30f2
noncomputable def c2345trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338c0ce0c3383f0ecf038330eccc3b3f0e
noncomputable def c2345trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2345trll c2345trlr
noncomputable def c2345trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0cf3033330cccfce0f33b3cce30f38c033
noncomputable def c2345trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccf333300cccc3330cccc0f33
noncomputable def c2345trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c2345trrl c2345trrr
noncomputable def c2345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2345trl c2345trr
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2345t⟩
theorem c2345tlll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlll.values = true := by
  decide +kernel
theorem c2345tllr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tllr.values = true := by
  decide +kernel
theorem c2345tll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c2345tlll c2345tllr (by decide +kernel) c2345tlll_closed c2345tllr_closed
theorem c2345tlrl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlrl.values = true := by
  decide +kernel
theorem c2345tlrr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlrr.values = true := by
  decide +kernel
theorem c2345tlr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2345tlrl c2345tlrr (by decide +kernel) c2345tlrl_closed c2345tlrr_closed
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2345tll c2345tlr (by decide +kernel) c2345tll_closed c2345tlr_closed
theorem c2345trll_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trll.values = true := by
  decide +kernel
theorem c2345trlr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trlr.values = true := by
  decide +kernel
theorem c2345trl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2345trll c2345trlr (by decide +kernel) c2345trll_closed c2345trlr_closed
theorem c2345trrl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trrl.values = true := by
  decide +kernel
theorem c2345trrr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trrr.values = true := by
  decide +kernel
theorem c2345trr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c2345trrl c2345trrr (by decide +kernel) c2345trrl_closed c2345trrr_closed
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2345trl c2345trr (by decide +kernel) c2345trl_closed c2345trr_closed
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1033357357
noncomputable def c2346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f1c0034cf3100cc4c331003c400cc300c40cf0000c030f00f3c0cc31
noncomputable def c2346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3703cdc03340ccdc33370f0d33c37030dc3034cc0d30c3400cd
noncomputable def c2346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2346tll c2346tlr
noncomputable def c2346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccfc8300e0f03b30f20f3cb3f32cf0cb33320c3cb3cf2
noncomputable def c2346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330f0cc033330cccc0330c0ccc3ce0f33803ce33f38cc33
noncomputable def c2346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2346trl c2346trr
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2346t⟩
theorem c2346tll_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tll.values = true := by
  decide +kernel
theorem c2346tlr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tlr.values = true := by
  decide +kernel
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2346tll c2346tlr (by decide +kernel) c2346tll_closed c2346tlr_closed
theorem c2346trl_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346trl.values = true := by
  decide +kernel
theorem c2346trr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346trr.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2346trl c2346trr (by decide +kernel) c2346trl_closed c2346trr_closed
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 2) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1033357377
noncomputable def c2347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc7000d30cc4cf31003c400cc300c40cf0000c030f00f3c0cc31
noncomputable def c2347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f373032c333403cdc0f370f0d33c37030dc3034cc0d30c3700cd
noncomputable def c2347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2347tll c2347tlr
noncomputable def c2347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383c0eccfc80ff2cffc80cf2cf3cb3f3200ccb3332cc3c803f2
noncomputable def c2347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33330cc3c3330ccccfce300cc3cce0c338ccce30f383033
noncomputable def c2347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2347trl c2347trr
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2347t⟩
theorem c2347tll_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tll.values = true := by
  decide +kernel
theorem c2347tlr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlr.values = true := by
  decide +kernel
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2347tll c2347tlr (by decide +kernel) c2347tll_closed c2347tlr_closed
theorem c2347trl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trl.values = true := by
  decide +kernel
theorem c2347trr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trr.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2347trl c2347trr (by decide +kernel) c2347trl_closed c2347trr_closed
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 1033357397
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4cc3130cc4cf310f3c000cc000c030f0033c0c031
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f34cf0dc03370ccdc0c34c30d300370c0d330370f0d
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce33338300e0f038c0cecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc033330ccc0f330c0cccc3330f38cfce300cc3c33
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 1033357477
noncomputable def c2349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4c031330c43cf0000c030f0033c000fc
noncomputable def c2349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf370f0d33c370c0d00fc7000d30034cc0d
noncomputable def c2349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2349tll c2349tlr
noncomputable def c2349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3383c0e3033b33f2cc0cb3c32cfcc8300e
noncomputable def c2349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc3c3303ccc30330f338cfce300cccc33
noncomputable def c2349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2349trl c2349trr
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2349t⟩
theorem c2349tll_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tll.values = true := by
  decide +kernel
theorem c2349tlr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tlr.values = true := by
  decide +kernel
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2349tll c2349tlr (by decide +kernel) c2349tll_closed c2349tlr_closed
theorem c2349trl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trl.values = true := by
  decide +kernel
theorem c2349trr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349trr.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2349trl c2349trr (by decide +kernel) c2349trl_closed c2349trr_closed
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 1033357537
noncomputable def c2350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc4c331300c4cc3133cc403f0003f00cf0000c030f00f3c00cfc
noncomputable def c2350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3334cccd33c3700cd30337030d30c370c0dc0034c00d330370f0d
noncomputable def c2350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2350tll c2350tlr
noncomputable def c2350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccfc8300e0f03b3f32cc3cb3c32c0f373032ccccb3cf2
noncomputable def c2350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf330f0ccc3330ccccc0330c0cc33ce0f338c3ce33f38cc33
noncomputable def c2350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2350trl c2350trr
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2350t⟩
theorem c2350tll_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tll.values = true := by
  decide +kernel
theorem c2350tlr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tlr.values = true := by
  decide +kernel
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2350tll c2350tlr (by decide +kernel) c2350tll_closed c2350tlr_closed
theorem c2350trl_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trl.values = true := by
  decide +kernel
theorem c2350trr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350trr.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2350trl c2350trr (by decide +kernel) c2350trl_closed c2350trr_closed
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 2) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 1033357557
noncomputable def c2351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4c031330c43cf0000c030f0033c000fc
noncomputable def c2351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf370f0d33c370c0d00fc7000d30034cc0d
noncomputable def c2351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2351tll c2351tlr
noncomputable def c2351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3383c0e3033b33f2cc0cb3c32cfcc8300e
noncomputable def c2351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc3c3303ccc30330f338cfce300cccc33
noncomputable def c2351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2351trl c2351trr
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2351t⟩
theorem c2351tll_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tll.values = true := by
  decide +kernel
theorem c2351tlr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tlr.values = true := by
  decide +kernel
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2351tll c2351tlr (by decide +kernel) c2351tll_closed c2351tlr_closed
theorem c2351trl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351trl.values = true := by
  decide +kernel
theorem c2351trr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351trr.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2351trl c2351trr (by decide +kernel) c2351trl_closed c2351trr_closed
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 1033357577
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc43cf0000c030f0033c000fc
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcd33c3403cdc0f34cc0dc0034c00dc30370f0d
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cecffc8300e0f03b33f2cf0cb3f3200fc80ff2
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33330cc3c3303cccc033333383cce33f383033
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 1033357597
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc40ff133cc4cc3130cc400f1033f00ff0003f00cf0000c030f00f3c0c031
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd33334c0cdc333403cd33c34c30dc3c34cc0d300370c0dc0c3700cd
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc338ccce0f03b3ff20c038c0cecf3cb3f32cc3cb3c3233f373032ccccb33f2
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc03f303cccc3330cccccf33330ccc0330c0cccfce30f3833ce0ff383c33
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 1097357217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0330338c0ef03b0ce0034cf1f3c40f100c3031c3c4c32
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8905357217
noncomputable def c2355tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc73f30300c4cc31cccc00f30000c003300ccc03f30
noncomputable def c2355tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33037000d300370c0d333c4c3f1003c4c0f1033c4cff1
noncomputable def c2355tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2355tlll c2355tllr
noncomputable def c2355tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f370ccd3333703cdc0334c0cd30c370f0d33c340ccd
noncomputable def c2355tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233f373032cf0cb3f32
noncomputable def c2355tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2355tlrl c2355tlrr
noncomputable def c2355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2355tll c2355tlr
noncomputable def c2355trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333b3f0e3033b30ce0cc3b330ecc0383c0ecf0383f0e
noncomputable def c2355trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0cf3033330cf3fce30f3b33ce33f38c033
noncomputable def c2355trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2355trll c2355trlr
noncomputable def c2355trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf3f330c3cf30f3ccccccf3300cccc3330cccc3f33
noncomputable def c2355trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0333ccccf00f3c00cfcf3cc03f303fccc0cf
noncomputable def c2355trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c2355trrl c2355trrr
noncomputable def c2355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c2355trl c2355trr
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2355t⟩
theorem c2355tlll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlll.values = true := by
  decide +kernel
theorem c2355tllr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tllr.values = true := by
  decide +kernel
theorem c2355tll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2355tlll c2355tllr (by decide +kernel) c2355tlll_closed c2355tllr_closed
theorem c2355tlrl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlrl.values = true := by
  decide +kernel
theorem c2355tlrr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlrr.values = true := by
  decide +kernel
theorem c2355tlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2355tlrl c2355tlrr (by decide +kernel) c2355tlrl_closed c2355tlrr_closed
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2355tll c2355tlr (by decide +kernel) c2355tll_closed c2355tlr_closed
theorem c2355trll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trll.values = true := by
  decide +kernel
theorem c2355trlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trlr.values = true := by
  decide +kernel
theorem c2355trl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2355trll c2355trlr (by decide +kernel) c2355trll_closed c2355trlr_closed
theorem c2355trrl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trrl.values = true := by
  decide +kernel
theorem c2355trrr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trrr.values = true := by
  decide +kernel
theorem c2355trr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c2355trrl c2355trrr (by decide +kernel) c2355trrl_closed c2355trrr_closed
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c2355trl c2355trr (by decide +kernel) c2355trl_closed c2355trr_closed
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 21705357217
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f37000d30334cccd300c400f1000c003f003fc00ff1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3f330c3cc0cff0ff38c0330c038c0ce0cf383333
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 521373297
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b003303b0fd30c80ce00f40f1c3c4c0c00c0c30c0c40fd
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 1161373297
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f100f703100c0c3030300f1
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3cecf380ce30c8cf2303b0ce
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 7689373397
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c730f1303c400f1c03c7c0f1300c430300c030c030000c30030f00c3c031
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc003cc0ce3c03bf00ef033b30320c03800fdfc3c7003dc03f7300e
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 201373497
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d03f70fdc0c40f100c0c3030f30f1
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3ce3f3bfce033b0ce33cbcf230383ce
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 7689373597
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c7c3300c0f30330000c0303000cc0c330
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2361tll c2361tlr
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033fc0ce0033ff30eccc38f30e3033b300ecc0c8300e003f4fcf1ff3c7003dc03f4330e
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 1481397217
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3200f40fdc3f70f133c703100c303003c7cf1
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f3ce3f3bfce033b0cef3c8c0ef0383ce
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 14281397217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f70f100f703100c3c3003c40fd
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcfceff38c03c3383cef3c8c0e033b3ce
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 393397297
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c700c00c30300033031
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f0ce000fc0e00f4c3230380ce
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 393397337
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1f00c400f1c03c4000cc0030c030000c30030f00c0c031
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033830033c03bf00e3033b30320c03bf0f1cc3c4f0f1c00f7300e
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 393397557
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03033b0ce303803d30cbc0e33c40f1c3c703c00c003cc0c7cf1
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 8265397217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1c03c4c0f1f03c4c031f00c4c030000c30030f00c000f1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f3033bc0ce0c00f300e3c03b3032fc3c7003d0c03bf00e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 4553397217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f70f100f703100c3c3003c40fd
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cfceff38c33c3383cef3c8c0e033b3ce
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 1033397337
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1033c70cf1303c400f1c03c7c0f1c0333c330003330330000c0033030cc0c031
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30333033bc0ce3cc38330eccc3bf30e0c03b003dcc0c8fcf10f3c73cf1ff3c7300e
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 1033397557
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00fcc3f00f1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c338ccef338c0e00f703d30c80ce
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 8905397217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4c0f1f03c70cf1003c7c330300c70330000c0033030cc300f1
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cf0c0cc00cf30338f30efcc3bc0ce0cc38300ecc03b003d3f3c7fcf1cc0cb330e
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 1289413297
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c031003c400cc000c0c0f03c3c00fcc
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cf0ce0003c300ef00f433fdcc0c8c0ce
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 14089413297
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x56d775da8001d70007f6a0000bd00015da8000051fdb5da800000dd771180000000000018075d1700000180000006d7711800000005771714
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb6bb89500000aee2328100000fb7ed281000aa00000281000001fdbf6b8000aa00019dc8001d70001546c0000000003281
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25190423976) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xaa00fedafd0000e00fedfdd017aa00000ae500005002bb8f5000aaaeebbac50155200000c9d000050033bea9000aafb6bbac503ae800003fdd
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3ae800000bd7000bd0001956e0000e002bbbc7000aa00007916000050000050e000056d77150e00005dd77150e000051fdbf536
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23386096927618) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2934683797) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x1fdbf0007faeebbfb6bb002bb00019dd7756d7751fdb500015dd7716d77100fed0000300000), (unpackWindows 7 4 5 0xbd001d70000e000aa03ae80000500000), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25190423976) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23386096927618) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 3) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2934683797) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 73413397
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c00f400f103f30c0310cfc433f003fc0f0f0000c0c0f000fc03ff0
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 137413397
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d03fc7003d00fc4c031003c433f10ffc033f003fc030f0000c0c0f03c3c00fcc
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f033c338c0ce0c33833cecc0c80ffd33ff4c3fd303f403fd0cff4300e
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 201413397
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f400f10cfc40fcc000c0c0f03c3c0c031
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc0ce3c3380ff20cff7303200fc8300e
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 393413397
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc300c4f3f033fc0fff03c3c0ccf0000c00c30303c0fcf0
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf70c3df30f70f3d0ffc7003d33cc400f10cfc7c03d
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f32ccfc83ffdcc0cb3c320cff70ffdf33f703fdf0ff7cffd
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf3ce33f38ffce3c338ccce0c0383c0e30338fcce
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 457413397
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fcf00cfc00ff03c3c00cf0000c0c0f00c3c03cf0
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf7003d300f7c03d00fc433f1300c40c31003c40ff1
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc80ffd33ff7303200ff4c3fdf3cf4c0fd333f433fd
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033f33833ce0ff380cce3033830ce3c3383cce
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 521413397
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4cf313ffc00fcc300c4fcf03cfc0f0f0000c0c0f0333c0cff0
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccfdc0ff70f3df3cf7c0fdf00f70c3d0cfc43ff1c00f7cc3d
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2ccfcb3c32cfcc800f20fff730320cff70ffdf3ff40c32
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03c0cfcce3cf38cfce30338f0cecffc8300e0f038ccce
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 585413397
noncomputable def c2380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4cff03ffc00fcc333c0fcf0000c0c0f03c3c0f3f0
noncomputable def c2380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf33f7cc3dc3cf7cf3dc00f7c03d003c433f10ffc70c3d
noncomputable def c2380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2380tll c2380tlr
noncomputable def c2380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b3c32cfccb33f2f3ff43ffdf0ff433fdc3ff73032
noncomputable def c2380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cffce0000c0c033f338f3ce30338f0ce33338cfce
noncomputable def c2380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2380trl c2380trr
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2380t⟩
theorem c2380tll_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tll.values = true := by
  decide +kernel
theorem c2380tlr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tlr.values = true := by
  decide +kernel
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2380tll c2380tlr (by decide +kernel) c2380tll_closed c2380tlr_closed
theorem c2380trl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380trl.values = true := by
  decide +kernel
theorem c2380trr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380trr.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2380trl c2380trr (by decide +kernel) c2380trl_closed c2380trr_closed
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 713413397
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00fcc
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f3330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 777413397
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f7c03d003c433f10ffc4fff003f30f0f0000c0c0f03cfc0c031
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffce03cccc0ce3c338f3ce0fff73032f0ff433fdf3ff4300e
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 841413397
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f4c0fd03fc400f10cfc7003d03f300ff00ffc0f0f0000c0c0f00cfc0c031
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f330cf38c0ce3c3380fce0ffcb30320cfc80ffd30ff433fd33ff4300e
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 2) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 1033413397
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3c0fcf00cfc0f0f0000c0c0f00c3c00cf0
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d03fc7003d300f403f103f30c031003c433f1
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330320cff40ffd33ff403fdf3cf4c0fd333f4c3fd
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc33ce0ff383cce3033830ce3c338fcce
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
