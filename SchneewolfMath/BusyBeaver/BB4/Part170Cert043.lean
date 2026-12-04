import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3110M : Machine 4 := unpackMachine4 1039141337
noncomputable def c3110tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaff39ea8f0002d313eb0000b8c4fac2ebfa67aa3c5fca002747000bea98c2c000000006000006318180bafe04ea8500028009eb0
noncomputable def c3110tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5fdf4c4f5117f7e273d445fdfa9cf5117f7ea93d445fde99cf5117f7ce73d44baff89ea8f2ebfea7aa3c5fde04cf5117f7d273d44
noncomputable def c3110tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3212587805244) c3110tlll c3110tllr
noncomputable def c3110tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x189f6e54000000328100018c0ca04000013db9505d69d531f0175cf54c7c5fde9d4f5117f7cf53d4400014c63172ebf8000281
noncomputable def c3110tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2f4c4d7d6ebfd3187e1baff8c61f8400b80095f5bafe9d51f86ebfcf547e105d7aa63f34175d318fcd05d78c63f36ebfea987e1
noncomputable def c3110tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100260646821) c3110tlrl c3110tlrr
noncomputable def c3110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1647089630532) c3110tll c3110tlr
noncomputable def c3110trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5fdfa9ea3497f7ce7a8d25fdf49ea3497f7e27a8d2000b8c618397f7813a8d25fca0000e08002800060e000b4c618397f7a67a8d2
noncomputable def c3110trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfbe349ea74fef8813a9d3fbe299ea74fef8ce7a9d35fdf8c6238be5380004835fdf3d523897f7ea988e25fdf4c623880560000483
noncomputable def c3110trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1647026981090) c3110trll c3110trlr
noncomputable def c3110trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfbe200267afef8d3189e301598c6278fef8e3189e30159aa6278fef8ea989e3fbe3a9ea74fef8a7549e3fbe33d5278c05653189e3
noncomputable def c3110trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfbe33d4e7afef8d3139ebfbe38c4e7afef8a7539ebfbe389ce7afef8ea739ebfbe299ce7afef8ce739ebfbe349ce7afef8ea939eb
noncomputable def c3110trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4327315028459) c3110trrl c3110trrr
noncomputable def c3110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4327417031123) c3110trl c3110trr
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3190896117) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xd4f589ea93d4e7a4cf404eb18c5318d5313d513aa4f534ea78c4e989ea93d4e789ce939ce734ce604cc0048000), (unpackWindows 7 3 5 0x175fc00bafef05d6bf940028000), c3110t⟩
theorem c3110tlll_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlll.values = true := by
  decide +kernel
theorem c3110tllr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tllr.values = true := by
  decide +kernel
theorem c3110tll_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3212587805244) c3110tlll c3110tllr (by decide +kernel) c3110tlll_closed c3110tllr_closed
theorem c3110tlrl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlrl.values = true := by
  decide +kernel
theorem c3110tlrr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlrr.values = true := by
  decide +kernel
theorem c3110tlr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100260646821) c3110tlrl c3110tlrr (by decide +kernel) c3110tlrl_closed c3110tlrr_closed
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1647089630532) c3110tll c3110tlr (by decide +kernel) c3110tll_closed c3110tlr_closed
theorem c3110trll_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trll.values = true := by
  decide +kernel
theorem c3110trlr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trlr.values = true := by
  decide +kernel
theorem c3110trl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1647026981090) c3110trll c3110trlr (by decide +kernel) c3110trll_closed c3110trlr_closed
theorem c3110trrl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trrl.values = true := by
  decide +kernel
theorem c3110trrr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trrr.values = true := by
  decide +kernel
theorem c3110trr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4327315028459) c3110trrl c3110trrr (by decide +kernel) c3110trrl_closed c3110trrr_closed
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4327417031123) c3110trl c3110trr (by decide +kernel) c3110trl_closed c3110trr_closed
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3190896117) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 1039141357
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40f133c7cf13333ccc00c0cf0f3c3c31
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0cfc32303bc0e0ff4ffdfcf4cfdf3f7ffd
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 1039141377
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3c3f7f0fdfc0f400f13c0f430fdfc333f3f03c33033f0000c030f03cfc3f031
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f3fc0ccc0f3fcc38330e3cc38c033fc0c8fffdffff40ffd3cff7f3fd0fff4300e
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 1039141437
noncomputable def c3113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c0ec0ccffd33f7cfd0ff7ffd
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3113t⟩
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 1039141457
noncomputable def c3114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c3114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ec0cfffdf3f43fd3ff7c32
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3114t⟩
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  decide +kernel
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 1039141477
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0ec0cfc320ff4ffdfff4c0e
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 1039141557
noncomputable def c3116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0ec0cfffdf3f43fd3ff7c32
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 1039461237
noncomputable def c3117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f333c3103c700c00c0cf0f3c0ccc
noncomputable def c3117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c32303b3fd33f7cfd0ff4ffd
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3117t⟩
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  decide +kernel
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 1039461257
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7c3103c70f13333ccc00c0cf0f3c0c31
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c32303b3fd33f7cfd0ff4ffd
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 1039461337
noncomputable def c3119tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ebe80f1a3c000a00276c0002d313db0000b8c4f6c000b9e98c2c000000006000006318180bafa001e85000bc698c2c
noncomputable def c3119tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14c63172ebed311a3cbafb8c468f2ebe9e91a3cbafb18c68f2ebed231a3cbafb88c68f2ebec691a3c
noncomputable def c3119tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3212264544828) c3119tlll c3119tllr
noncomputable def c3119tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4eee54000000328100018c0ca04175e234c7405d678d31d0175c634c7405d748d31d2ebe8000281
noncomputable def c3119tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbafb18d1f86ebe80f47e1bafa78d1f84175d318ecd05d60003a941759e98ecd05d71a63b34175e318ecd
noncomputable def c3119tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103267221) c3119tlrl c3119tlrr
noncomputable def c3119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100261645428) c3119tll c3119tlr
noncomputable def c3119trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17d28000382002e00257b400bd3135ed002f8c4d7b6ebed3187e1bafb88d1f86ebe9e987e1bafb1a61f86ebee3187e1
noncomputable def c3119trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5f5f88c63497d7c6318d25f5f48c63497d780f18d2000b4c61838002e31860e5f5e001e3497d79e318d2
noncomputable def c3119trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c3119trll c3119trlr
noncomputable def c3119trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5f5f88d23897d7c6348e25f5f48d23897d780f48e25f5f1a463497d7d3118d25f5f8c463497d79e348e2
noncomputable def c3119trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1598c6278c05646989e301594c6278c05600004835f5f1a623897d7d3188e25f5f8c623880561e989e3
noncomputable def c3119trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638427887842) c3119trrl c3119trrr
noncomputable def c3119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1638427859154) c3119trl c3119trr
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3212319082465) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x18c6298c46983d3188d291a46343c6803d3189d313c6234c463489e91c46348c63189e3101e200240038000), (unpackWindows 5 3 5 0x5d7d002e0bac0028000), c3119t⟩
theorem c3119tlll_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tlll.values = true := by
  decide +kernel
theorem c3119tllr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tllr.values = true := by
  decide +kernel
theorem c3119tll_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3212264544828) c3119tlll c3119tllr (by decide +kernel) c3119tlll_closed c3119tllr_closed
theorem c3119tlrl_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tlrl.values = true := by
  decide +kernel
theorem c3119tlrr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tlrr.values = true := by
  decide +kernel
theorem c3119tlr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103267221) c3119tlrl c3119tlrr (by decide +kernel) c3119tlrl_closed c3119tlrr_closed
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100261645428) c3119tll c3119tlr (by decide +kernel) c3119tll_closed c3119tlr_closed
theorem c3119trll_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trll.values = true := by
  decide +kernel
theorem c3119trlr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trlr.values = true := by
  decide +kernel
theorem c3119trl_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c3119trll c3119trlr (by decide +kernel) c3119trll_closed c3119trlr_closed
theorem c3119trrl_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trrl.values = true := by
  decide +kernel
theorem c3119trrr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trrr.values = true := by
  decide +kernel
theorem c3119trr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638427887842) c3119trrl c3119trrr (by decide +kernel) c3119trrl_closed c3119trrr_closed
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1638427859154) c3119trl c3119trr (by decide +kernel) c3119trl_closed c3119trr_closed
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 2) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3212319082465) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 1039461357
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40f133c7cf13333ccc00c0cf0f3c3c31
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc32303bc0e0ff4ffdfcf4cfdf3f7ffd
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 1039461377
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3c3f7f0fdfc0f400f13c0f430fdfc333f3f03c33033f0000c030f03cfc3f031
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3fcc38330e3cc38c033fc0c8fffdffff40ffd3cff7f3fd0fff4300e
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 2) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 1039461437
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffd33f7cfd0ff7ffd
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 1039461457
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc323038ffdf3f43fdfff7c3df0c40f133f003033c3cf0f3f0cfd
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 1039461477
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef03bffdf3f43fd3ff7c32
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 1039461557
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc323038ffdf3f43fdfff7c3df0c40f133f003033c3cf0f3f0cfd
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 1039621217
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033fff43fd3ff7c3233f40f1f0f7cf000c0cf0f0c7cfd
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 2319781217
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7c3100c0cf0f3c00f1
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfc32cff4ffdfff4c0e
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 15119781217
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f130f7c3df3c3c3100c0c3033c00f1
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fcc0e333bcce3ff7ffdf3f43fdcff7c32
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 4879941217
noncomputable def c3129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff7cfd0ff73fdffc7c3d0fc73f13fc4cfd
noncomputable def c3129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3129tll c3129tlr
noncomputable def c3129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fce30380cef0c800ec038cce
noncomputable def c3129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cfc03c0cf03cf0f3003f0cf
noncomputable def c3129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3129trl c3129trr
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3129t⟩
theorem c3129tll_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tll.values = true := by
  decide +kernel
theorem c3129tlr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tlr.values = true := by
  decide +kernel
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3129tll c3129tlr (by decide +kernel) c3129tll_closed c3129tlr_closed
theorem c3129trl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trl.values = true := by
  decide +kernel
theorem c3129trr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trr.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3129trl c3129trr (by decide +kernel) c3129trl_closed c3129trr_closed
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 11279941217
noncomputable def c3130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1fcc40f1f3c4ff0ffc3cf000c0cf00fc3c31
noncomputable def c3130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf2f0c83323cc8ffdfff7cfdfcf4cfd0ff4c32
noncomputable def c3130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3130tll c3130tlr
noncomputable def c3130trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccc0f33f3bfcec0cff0e333830e303bc0e3c3bcce
noncomputable def c3130trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33f3cfcc3c0cf0fcf3f3c03f0cf
noncomputable def c3130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3130trl c3130trr
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3130t⟩
theorem c3130tll_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tll.values = true := by
  decide +kernel
theorem c3130tlr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tlr.values = true := by
  decide +kernel
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3130tll c3130tlr (by decide +kernel) c3130tll_closed c3130tlr_closed
theorem c3130trl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130trl.values = true := by
  decide +kernel
theorem c3130trr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130trr.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3130trl c3130trr (by decide +kernel) c3130trl_closed c3130trr_closed
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 24079941217
noncomputable def c3131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43f000c0cf0f3c3c31
noncomputable def c3131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbffdf3f43fd3ff7c32
noncomputable def c3131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3131tll c3131tlr
noncomputable def c3131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcec0cc3ceffc8c0e3338fce
noncomputable def c3131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c3131trl c3131trr
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3131t⟩
theorem c3131tll_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tll.values = true := by
  decide +kernel
theorem c3131tlr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tlr.values = true := by
  decide +kernel
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3131tll c3131tlr (by decide +kernel) c3131tll_closed c3131tlr_closed
theorem c3131trl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131trl.values = true := by
  decide +kernel
theorem c3131trr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131trr.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c3131trl c3131trr (by decide +kernel) c3131trl_closed c3131trr_closed
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 2316909217
noncomputable def c3132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b033c3c43fd00c0cf003c73fd
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3132t⟩
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  decide +kernel
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 3597069217
noncomputable def c3133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70f133c7cf1f3c003100c303033c00f1
noncomputable def c3133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e3ff7ffd300bc0e
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3133t⟩
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133tl.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133tr.values = true := by
  decide +kernel
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 3598669217
noncomputable def c3134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70f133f7cfdf3c003100c3c3033c00f1
noncomputable def c3134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e3ff7ffd30cbc0e
noncomputable def c3134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3134tl c3134tr
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3134t⟩
theorem c3134tl_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134tl.values = true := by
  decide +kernel
theorem c3134tr_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134tr.values = true := by
  decide +kernel
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3134tl c3134tr (by decide +kernel) c3134tl_closed c3134tr_closed
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 4877069217
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03c0023038ccec3c43fd00c0cf003c73fd
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 4878349217
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cf0330008c0ecff4ffdfff4cce
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 4878669217
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f303b3fd00c8ccec3f70f103f4cf000c0c3003c43fd
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 4879949217
noncomputable def c3138tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c3138tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4ff1c3c43f1cfc7ff1
noncomputable def c3138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3138tll c3138tlr
noncomputable def c3138trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f38fceff38cce0038c0e033bcce
noncomputable def c3138trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cf0f3003c0cf
noncomputable def c3138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3138trl c3138trr
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3138t⟩
theorem c3138tll_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tll.values = true := by
  decide +kernel
theorem c3138tlr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tlr.values = true := by
  decide +kernel
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3138tll c3138tlr (by decide +kernel) c3138tll_closed c3138tlr_closed
theorem c3138trl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138trl.values = true := by
  decide +kernel
theorem c3138trr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138trr.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3138trl c3138trr (by decide +kernel) c3138trl_closed c3138trr_closed
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 9997069217
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7cf000c303033c0c31
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e3ff7ffdf00bc0e
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 9998669217
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f133f7cf000c3c3033c0c31
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e3ff7ffdf0cbc0e
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 11278349217
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccc0e333b03300083f10ff4cf000c00f003c4c02
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 11279949217
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03fd
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00fcc3c0cf03cf0f33f3b033cccf3f3
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 15116909217
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc0e0ff73fd333b0f103f4cf000c0c3003c70fd
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 16397069217
noncomputable def c3144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70f133c7cf1f3c0c3100c303033c00f1
noncomputable def c3144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0e3ff7ffdf00bc0e
noncomputable def c3144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3144tl c3144tr
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3144t⟩
theorem c3144tl_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144tl.values = true := by
  decide +kernel
theorem c3144tr_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144tr.values = true := by
  decide +kernel
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3144tl c3144tr (by decide +kernel) c3144tl_closed c3144tr_closed
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 16398669217
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70f133f7cfdf3c0c3100c3c3033c00f1
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0e3ff7ffdf0cbc0e
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 17677069217
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c4cf1f3c7cf000c303033c00f1
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0e3ff7ffd300bc0e
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 17678669217
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c4cfdf3f7cf000c3c3033c00f1
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc0e3ff7ffd30cbc0e
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 24078349217
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4cf000c00f03fc03fd
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33f3b0330ccf3f3
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 24079949217
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20ff4cf20fc80f100c0cf00fc03f1
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33338fcec0cf03f
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 25356909257
noncomputable def c3150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3c0fcc0e333b03303c40fd00c0cf00f303fd
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3150t⟩
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  decide +kernel
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 25356909457
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f133f7cfd0ff0ffc00c0cf0f3c3ffc
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0cccf3f3ccccefff4c0ef03bcce
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 3596917237
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccccf30383fdcff7033c3c70cc03c400c00c0cf0033303d
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 3596917257
noncomputable def c3153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccccf30383fdcff703300f40f1c3c40cc00c0cf0c33303d
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3153t⟩
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  decide +kernel
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 3596917337
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f1303c4c03d0c3c330f0000c03330cccc0c0cc
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c330fccc3c30cfcc038c03300ff4c3fd0c03b3033
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 3596917457
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f7cfc03c70f103f30fc00c0cf0f3c0cfc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccffff4c0e0ff73fd3ff7033
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 3596917477
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33333cc0e0ff73fdc0cc0f1c3c40fc00c0cf0c3f303d
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 4877077217
noncomputable def c3157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c3157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cf033c03cc0e33380023ff7ffdc03bcce
noncomputable def c3157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3157tl c3157tr
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3157t⟩
theorem c3157tl_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tl.values = true := by
  decide +kernel
theorem c3157tr_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157tr.values = true := by
  decide +kernel
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3157tl c3157tr (by decide +kernel) c3157tl_closed c3157tr_closed
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 4877237217
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43fdcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f033f338033c03f00e30380023ff7ffd3008cce
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 4878357217
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43fd0fc73f13fc7cf003c70f000c00f033c30f1
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cf033c03cc0e33380023ff7ffdc03bcce
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 4878677217
noncomputable def c3160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3fc43f1cfc7ff103c4cf0f3c00f000c0c30c3c30f1
noncomputable def c3160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0ccc0f333b00e30380323ff7ffdc0cbcce
noncomputable def c3160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3160tl c3160tr
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3160t⟩
theorem c3160tl_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tl.values = true := by
  decide +kernel
theorem c3160tr_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160tr.values = true := by
  decide +kernel
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3160tl c3160tr (by decide +kernel) c3160tl_closed c3160tr_closed
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 4878837217
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43fdcfc70f10fc4ff1f0c7cf030c70f000c00f033c00f1
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f033f338033c03f00e30380323ff7ffdf0c8cce
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 4879957217
noncomputable def c3162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03bffd00c800e0ff73fdcfc4ff1ffc4ffd
noncomputable def c3162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3162tll c3162tlr
noncomputable def c3162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303ccfceff38033f3383ce033b0ce333b3ce
noncomputable def c3162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c3162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3162trl c3162trr
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3162t⟩
theorem c3162tll_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tll.values = true := by
  decide +kernel
theorem c3162tlr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tlr.values = true := by
  decide +kernel
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3162tll c3162tlr (by decide +kernel) c3162tll_closed c3162tlr_closed
theorem c3162trl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162trl.values = true := by
  decide +kernel
theorem c3162trr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162trr.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3162trl c3162trr (by decide +kernel) c3162trl_closed c3162trr_closed
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 8716917257
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ec0cc0f100c0cf00c303fd
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 8716917457
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3c03c433c00c0cf0f3c0f3c
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f033333cc0e0ff4ffdfff7c0e
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 9996917237
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccccf0ff4c0ec0cc3cc03c400c00c0cf0033033d
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 9996917257
noncomputable def c3166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33ccc0fc0cc3fd3038c330cf40f100f40cc00c0cf00f300fd
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  decide +kernel
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 9996917337
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c433d0ff4ff000c033033c03cc
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf3c0cf333c3cf3f3
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 9996917437
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d03c4ffcfff0c3df3f3c3c33f0cf000c3c30f3c03fc
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3cfc3333cfc0f3038ffdfff7cfdfcf4cfd0ff7033
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 9996917457
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3dfff00f1f0f7cfc0ff3cf000c0cf033f0ffc
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf3f0cccf3f03fffd30383fd33f7cfd3ff7033
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 9996917497
noncomputable def c3170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ec0cccf303c433d00c0cf00ff03fd
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3170t⟩
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  decide +kernel
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 11277237217
noncomputable def c3171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0c0c40f10fc33f000c0cf0f3c0ff0
noncomputable def c3171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bffd300bc020ff73fdcfc4ff1ffc4ffd
noncomputable def c3171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3171tll c3171tlr
noncomputable def c3171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce3c3bf0e303830ecc38cce
noncomputable def c3171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccfcf3cfcfc03f0cfc3cc3f3cfccccf
noncomputable def c3171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3171trl c3171trr
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3171t⟩
theorem c3171tll_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tll.values = true := by
  decide +kernel
theorem c3171tlr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tlr.values = true := by
  decide +kernel
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3171tll c3171tlr (by decide +kernel) c3171tll_closed c3171tlr_closed
theorem c3171trl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171trl.values = true := by
  decide +kernel
theorem c3171trr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171trr.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3171trl c3171trr (by decide +kernel) c3171trl_closed c3171trr_closed
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 11278357217
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce0c38f0e3c080023008c0e0fc4ff003c4cf000c00f00fc03fd
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfcfcf0f30fcf33300cf03303cc00f
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 11278837217
noncomputable def c3173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1ffc3c3103c43f000c0cf0f3c0ff0
noncomputable def c3173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ef0c8f32fccbffdffc43fd3ff4c32
noncomputable def c3173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3173tll c3173tlr
noncomputable def c3173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f3bfcec0cccce0c38f0efc3bcce
noncomputable def c3173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33f3cf3f3f0cf0fcf3f3c03cccf
noncomputable def c3173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3173trl c3173trr
noncomputable def c3173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3173tl c3173tr
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173tll_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tll.values = true := by
  decide +kernel
theorem c3173tlr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tlr.values = true := by
  decide +kernel
theorem c3173tl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3173tll c3173tlr (by decide +kernel) c3173tll_closed c3173tlr_closed
theorem c3173trl_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173trl.values = true := by
  decide +kernel
theorem c3173trr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173trr.values = true := by
  decide +kernel
theorem c3173tr_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3173trl c3173trr (by decide +kernel) c3173trl_closed c3173trr_closed
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3173tl c3173tr (by decide +kernel) c3173tl_closed c3173tr_closed
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 11279957217
noncomputable def c3174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38cce30383323cc830e0ff40f10fc43f000c0cf03fc0c32
noncomputable def c3174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3f0cfcc3c0cf333c3f3cfcc0f3c0cf333c3cf00f
noncomputable def c3174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3174tl c3174tr
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3174t⟩
theorem c3174tl_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tl.values = true := by
  decide +kernel
theorem c3174tr_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174tr.values = true := by
  decide +kernel
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3174tl c3174tr (by decide +kernel) c3174tl_closed c3174tr_closed
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 16396917237
noncomputable def c3175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3300f1c3c700c00c0cf0f3c0ccc
noncomputable def c3175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc0ecff4ffdfff7033
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3175t⟩
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tl.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tr.values = true := by
  decide +kernel
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 16396917257
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f7ccc03c70f103330cc00c0cf0f3c0ccc
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc33f0cccfffff4c0e0ff73fd3ff7033
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 16396917337
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4f33d3fcf4f03d3ff3000f13f0f4fccc0fc30f0cc0303000300c3c03cf00cc30f3cc
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffffcc30ffff3cfff33fc3cff3f3fcccffc3330ccff0330f038c033330cccf33
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 16396917397
noncomputable def c3178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4cf1f3c7c3d3333ccc00c0cf0f3c00f1
noncomputable def c3178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcf3ffcfccffc0cfc33fff4c0ef03833f
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tl.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178tr.values = true := by
  decide +kernel
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 16396917457
noncomputable def c3179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3038ffdfff7033f0f7cfc03c7cf000c0cf033f03fd
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3179t⟩
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  decide +kernel
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 16396917477
noncomputable def c3180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc0efff4c0ec0cc3fd03c7c3d33f003033c3cf0f3f0ffd
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3180t⟩
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  decide +kernel
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 16396917537
noncomputable def c3181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22b680f3cbc5b5f99e66d1ed7e6799b4045799e66d16d79e799b47b5e79e66d0a87e6799b4045679e66d000880f3cac00233ccf2b00028007aa0000000006000004f33180000b99e6a80a879e799b4
noncomputable def c3181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d62540004f358950000000ca056d780079dc7b5e001e7700006663281000199e6711af6cf33cbc000079e67122b6cf33cbc6bda03cf2f00544f33cbc43db3ccf2f011580079dc
noncomputable def c3181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1165681966268) c3181tll c3181tlr
noncomputable def c3181trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1500000e0e2bb8000383000a00010396d7cf336e57b5f3ccdb94002cf3340e04573ccdb956d780f36e57b5e03cdb9411580f36e55b5e0002e75ed78000b9d2a1e03cdb94a87cf336e5
noncomputable def c3181trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2279e575c008e6795d76bdb99e5f3e2b6e6797cf43db99e5f3c00880075d76bda79e5f3e2b69e797cf43da79e5f3daf680077cf8ada001df3d0f680077cf015079e5f3c05466797cf
noncomputable def c3181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1854217913219) c3181trl c3181trr
noncomputable def c3181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74490842013) c3181tl c3181tr
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x333c9e799e6603cc0038000), (unpackWindows 11 3 5 0x45ed7adaf2a1ed7b50f6c56d045602a00028000), c3181t⟩
theorem c3181tll_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tll.values = true := by
  decide +kernel
theorem c3181tlr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tlr.values = true := by
  decide +kernel
theorem c3181tl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1165681966268) c3181tll c3181tlr (by decide +kernel) c3181tll_closed c3181tlr_closed
theorem c3181trl_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trl.values = true := by
  decide +kernel
theorem c3181trr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181trr.values = true := by
  decide +kernel
theorem c3181tr_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1854217913219) c3181trl c3181trr (by decide +kernel) c3181trl_closed c3181trr_closed
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 2) c3181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74490842013) c3181tl c3181tr (by decide +kernel) c3181tl_closed c3181tr_closed
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 16396917557
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3038ffdfff7033f0f7cfc03c7cf000c0cf033f03fd
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 16396917577
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd30f7c3d0ff7cfc03c7cf000c0cf033f30f1
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3303ff0ff3f3bfce30383cecf3b033
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 17676917217
noncomputable def c3184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff303bc0ec0cc3fd3ff7cf000c0cf003c7ffd
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3184t⟩
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  decide +kernel
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 18956917377
noncomputable def c3185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff4300e0fff403fd03ff4fffdfc333f3f03c33033f0000c030f03cfc000f1
noncomputable def c3185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3fffc3fc30ff3c3fc33ff3c0fcc0f3f03ccc0333cc3bf30efc0cff03f
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3185t⟩
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tl.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tr.values = true := by
  decide +kernel
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 18956917577
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c0e0ff73fd3ff7cfc03c7cf000c0cf033f30f1
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3f03ff0ffc0cfc33cf38fceff38c3f
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 24077877217
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0ff43c23038ff000c033033c00f1
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fff3f3c0cf333c3cc0ff
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 24078357217
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ce3c38cce3f08cc20f08c0e0ff40f10fc4cf000c00f03fc00c2
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33fc0ffc3fc3ff0cff3f3c0ff333c0cc333c3cf33f
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 24079957217
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3338cf20fc8ff203c43f100c0cf00fc03fd
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ffc0fc0ff3f3b0330fcf0ff
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 2316933257
noncomputable def c3190tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcab2001eaa00029eafaa8000a001eaa0aa900176a0caa4005da80aac8007aa82aa4fac5a80aa91eb16a0caa47ac5a800001eaf180000000006032a900001800000fabc6032a93eb16a0
noncomputable def c3190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3d5e5400055f57950000000ca04aa93eaf454caa4fabd15000055e32812aa47abd150aa90007454caa4001d150aacbeafaa8cab27abeaa0002beafaa8cab2fabeaa32a91eaf454
noncomputable def c3190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733532060328) c3190tll c3190tlr
noncomputable def c3190trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcab200014380029eaf50e565557d5f9559500f57e5015557d5f94002800050e56540bb7325595562dcc901540bb73255950003cc9549003d62f552455f58bd015558b732405500f57e5
noncomputable def c3190trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x159555f59475654000257c05555f593f56540000e0c05500f593f565403d651caac8017536cab2005d4d8aacbeb15362ab27ac54db2ac9eb1536cab2fac54d80550000383
noncomputable def c3190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736818446) c3190trl c3190trr
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1452772690845) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x17abea03d5f589eb17d5e7abc0038000), (unpackWindows 8 3 5 0xcab255672a91552565402a80028000), c3190t⟩
theorem c3190tll_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tll.values = true := by
  decide +kernel
theorem c3190tlr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tlr.values = true := by
  decide +kernel
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733532060328) c3190tll c3190tlr (by decide +kernel) c3190tll_closed c3190tlr_closed
theorem c3190trl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190trl.values = true := by
  decide +kernel
theorem c3190trr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190trr.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736818446) c3190trl c3190trr (by decide +kernel) c3190trl_closed c3190trr_closed
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1452772690845) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 2316933457
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15403d64fc0029eaf50e01540000e0d52680008dd54920002e7552680008c5000a000143800055e32812aa4001d3500000003281000a001eaa0000000018000007abc600aa900176a42aa40045ad000000f5795
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 4 3 5 0x2aa402a80028000), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 2) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 2316933477
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa003cda96aa800f36a50001378ca0550480079d80000000ca0400000f37952aa0001d330b551e6dcc0ad5479b730000280079a8000000006000001e6f180015479b7302aa800074cc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad5403ce0dc05500f383f826c0000e0eb5a9e6d56601540000e0cb5500f3837016a79b55980029e6f50e54120002c7ab5acdb9aa9016b36e6aa4b5acdb9aa9000a0001438b5a9e6d566
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752589481) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cde79b40038000), (unpackWindows 11 3 5 0x15ad4b5a80b5aaa05542b5516aa0154a8240028000), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 2) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752589481) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 3597253217
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab200002e94002a579ab10001378ca06ac800002810000000ca040000133795314c0000a04b560017cc0ad58005f30000280099b000000000600000266f180015804af3020530000281
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15804ce0feb56000085f0158000120cb5a8017666ad6a005d998b56000982f000a99bd8399028000302000a0001838ac800095cd2d6a0be6ac6b5a82f9ab1298a0000c0805a812b666
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24296528561) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb81334cde04ac0048000), (unpackWindows 13 3 5 0x56b52d6a02d6ac856ac2d5802b205318a6640a53140028000), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 2) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24296528561) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 3597413217
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a0be6ac4b5a82f9ab1ab200002e940004de3281000004cde54002a579ab1ab200000a04b560017cc0ad58005f30000280099b000000000600000266f180015804af3000000003281
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15804ce0feb56000085f0158000120cb5a8017666ad6a005d998b56000982f000a99bd838c630000302000a000183a05300003022b2000257359028000302298c0000c0805a812b666
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979234028209) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb81334cde04ac0048000), (unpackWindows 13 3 5 0x56b52d6a02d6ac856ac2d5802b0c6314c6814cc8140028000), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979234028209) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 3597573217
noncomputable def c3195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb760019dc0bdd80067702f76012bdc02dd899bf702f76266fdc0000a0026ac0056012bdc00000000060000026af180640a0026660b76012bdc0
noncomputable def c3195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5bcdfbbb12def37eeec405ba57bbb12dee95eeec6f7ba57bbb1000004d5e56ec80000ca50000000ca0400055e3281bb2004cde54002a57bbb1
noncomputable def c3195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214783021697) c3195tll c3195tlr
noncomputable def c3195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb7b812b66ebdee04ad9b8002800060e000a9abd83805b812b66ebb200025734ac800095d5016e0ceeec4b7b833bbb1bdee0ceeec59028000302
noncomputable def c3195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbdd8000219ef76000982fbdd804ce0fc056013583f814c000120c0560000483bdee99bd9b8b7b801966ebdee00659b8b76000982f
noncomputable def c3195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789106325102) c3195trl c3195trr
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263048956849) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3204d4099a6af4cde04ac0048000), (unpackWindows 10 3 5 0x2f7b96f7016f7642f7616ec0158c8140028000), c3195t⟩
theorem c3195tll_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tll.values = true := by
  decide +kernel
theorem c3195tlr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tlr.values = true := by
  decide +kernel
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214783021697) c3195tll c3195tlr (by decide +kernel) c3195tll_closed c3195tlr_closed
theorem c3195trl_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195trl.values = true := by
  decide +kernel
theorem c3195trr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195trr.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789106325102) c3195trl c3195trr (by decide +kernel) c3195trl_closed c3195trr_closed
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 2) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263048956849) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
