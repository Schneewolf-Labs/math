import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1000M : Machine 4 := unpackMachine4 24743901217
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cf1ffc400df0c7f3100c033000c40f1
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f008f02fc0bfcd3c37f0df334c02
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff80c30f0ff3e30fbc3e3cfbcfe
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 24743909217
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc02f337fcdfc0bc0df3c7ff1fcc40300cc3c3103c7f0d
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 24743917217
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc02f337fcdfc0bc0df3c7ff1fcc40300cc3c3103c7f0d
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 24743941217
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc02f3f7ffdfc0bc3df3c7ff1fcc40300cc3c3103c7f3d
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 24743949217
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc02f3f7ffdfc0bc3df3c7ff1fcc40300cc3c3103c7f3d
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 24743957217
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173bbe2dac55cee6cbeb14055be2d9a15cee0336b1573bb62dac50000000ca0400035032810000000060000045a818001560000a04055b62d9a1
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66c5a5cab9e5f1bb60000d8b500c0558006697000b16a1638ab999b1bb65cef9cbeb14ab28000302000a0001638ab9c5b1bb6
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596594518725) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x277a9b39cbf9deb1ce72fe77a80d9cbf9dead8e72fe77abe39cbf9dea66c72de77ac5b1cb7000a03362bc002be2d8af9dea001b2de77ae5f1cb7
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ae79cbe37d73be7397d72ae66cbe37cab9c72f8df5ceef8e5f5d73b9b397d7015797c5b3d73b80d97d75ceed8e5f5d73bc7397d7
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2713051176127) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73078423) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x339cc7393672f8e5b1c80d9cbe316c4cd8e72f8e5e6cbdf16b62d019b16a00030000), (unpackWindows 5 3 5 0x2e772ae602ac0028000), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596594518725) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2713051176127) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73078423) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 24743981217
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c43f1ffc7f3100c0330f0c40f1
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f00bf02f308ffd33f7cfd0ff7ffd
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3ffbffe0f0ccfef0f8f3efcfbcfe
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 24743989217
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f3100c0330f0c40f1
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbfc230fbf02f3f7ffdf00bcc2
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1007tll c1007tlr
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3f0f0cc3f3ffbf3e33fbcfefff8f3f
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 24743997217
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcc2ff0bc02f3f7ffdfc0bc3df3c7ff1fcc40300cc3c3103c7f3d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ffcfe3cfbf3efff8f3f
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 24807845217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2fc00830c20f3080f31000c0f03100cc400f1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0c3fcf03f0c0f80cc303f0c033f
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 24871845217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff02fcf0bf002ff0080f023fcc400f1000c0f0313f0c40002
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff00ffcfc3f3fcfc30ff0300c0fc30c0f83c3e0000cf03f
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262082) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262082) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 25063845237
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0203c70f1ff333cc3f33c31f3330cc333300c00c000c03303cc
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 25063845337
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff008ff31003c7f0020cf30f031000c00c3003c30fc31
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcff3f0c3fc3cff03fccf03ffcf08303e0f0f8fc3f
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 25063845497
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f3f008c3ef0c403033f0ffc03c4c3f
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 25383861217
noncomputable def c1014tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc2b867d63e0ade19f58f8c4da67d63c393699f58f0f4da67d63c005699f58f054da67d63c0b8519f58f0000000006000006de91809e1467d63c1b3699f58f0
noncomputable def c1014tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15afdbf89405c3eb19a9573c0002e65bcf0000b99f7bc0002e6405680002810000000ca079ef19f58f8573c67d63e1bcf19f58f8f7bc67d63e00003d23281
noncomputable def c1014tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2670960007416) c1014tlll c1014tllr
noncomputable def c1014tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5726fac70d5bc9beb1c359b66fac70d4b89beb1c359e26fac70d4002beb1c35c2a6fac70d793c3eb19a96cf0fac66a713c3eb19a9f4f0fac66a4ad9beb1c35
noncomputable def c1014tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf4f067d5514b8500cfe556cf067d551713c19f5545e4f067d5514ade19fbf3d017067d55166de0006f3df7a6fac70d70ae0006f3de7bc001bcf553c19f5545
noncomputable def c1014tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3979755592757) c1014tlrl c1014tlrr
noncomputable def c1014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459280877993) c1014tll c1014tlr
noncomputable def c1014trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6cdafac67c7136beb19f19e14fac67c4056beb19f154dafac67c7d3680cfe556f3c033fdb713680cfe5554da033f955b3680cfe55e4da033f954b853eb19f1
noncomputable def c1014trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7ae0000c08002800068ef7bcfac67e4ad28000302e7ae0000c095cf3eb19f96f3cfac67e4ade3eb19f9f4dafac67c70ae3eb19f99b78fac67e79ef3eb19f9
noncomputable def c1014trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3931705645553) c1014trll c1014trlr
noncomputable def c1014trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a0019e5c00019fb797e7a667d5b1bde999f56c60000fdbd20e78999f56c6572667d5b1a6d999f56c6c2a667d5b18ad999f56c62e2667d5b19bc999f56c6
noncomputable def c1014trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x39ef00cfafbf7bc033ebee6de00cfafb573c033ebedbcf00cfafbf7bc0019f7f0ae00cfafb573c0019f7dbcf00067dfe7bc0019f7cade00cfafb
noncomputable def c1014trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671940023) c1014trrl c1014trrr
noncomputable def c1014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786339470) c1014trl c1014trr
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2715762359893) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67eccfabf6f019fb7a40030000), (unpackWindows 32 3 5 0xf7bdcf79bcf2b9e9b7856f30ae7a78e4f189e1b3c2a780171ef4f9e9b79357273c4cb89cdb32b67854fd36f26dc4dad9b553680ad9e145c280028000), c1014t⟩
theorem c1014tlll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlll.values = true := by
  decide +kernel
theorem c1014tllr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tllr.values = true := by
  decide +kernel
theorem c1014tll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2670960007416) c1014tlll c1014tllr (by decide +kernel) c1014tlll_closed c1014tllr_closed
theorem c1014tlrl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlrl.values = true := by
  decide +kernel
theorem c1014tlrr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlrr.values = true := by
  decide +kernel
theorem c1014tlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3979755592757) c1014tlrl c1014tlrr (by decide +kernel) c1014tlrl_closed c1014tlrr_closed
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459280877993) c1014tll c1014tlr (by decide +kernel) c1014tll_closed c1014tlr_closed
theorem c1014trll_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trll.values = true := by
  decide +kernel
theorem c1014trlr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trlr.values = true := by
  decide +kernel
theorem c1014trl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3931705645553) c1014trll c1014trlr (by decide +kernel) c1014trll_closed c1014trlr_closed
theorem c1014trrl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trrl.values = true := by
  decide +kernel
theorem c1014trrr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trrr.values = true := by
  decide +kernel
theorem c1014trr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671940023) c1014trrl c1014trrr (by decide +kernel) c1014trrl_closed c1014trrr_closed
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786339470) c1014trl c1014trr (by decide +kernel) c1014trl_closed c1014trr_closed
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2715762359893) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 25383901217
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf10fc7ff1f0c7f3100c03f000c40f1
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bc023c0bf02f337fcdf034f0dfc34c02
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f3fcf8cfe30fbc3e3cfbcfe
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 25383909217
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8f3ef00bccdff34c3effc7cf10fc7c3100c03f003c7c0d
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcffe33fbcfefffbc3f
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 25383917217
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3100c03f0f0c40f1
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcc2ff0bc02fc37ccdff37f02
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffe0fcfcfe3cfbf3e33f8ffe
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 25383941217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c0203c43f100c03f0f0c7c3d
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ff83f330fccff
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 25383949217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cfefff7c0230f83f1f0f7c3100c03f003c7cfd
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffe0fcc0ff
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 25383957217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe03fcc303e3fff7f0020cff80ff13c3f4f031000c00ff0003c4f3fd
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 25383981217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c02f3f43fd3ff43f1f0f7c3100c03f003c4cfd
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33f8ffe0fcc0ff
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 25383989217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33fbcfdfff7c0203c43f100c03f0f0c7c3d
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffe0fcc0ff
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 25383997217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdfff7c0203c43f100c03f0f0c7c3d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ff83f330fccff
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 25511845217
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff00ffc0ff300ccc0f333c0fc0cc203f0800f1000c0f031fc008303e
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 1064173297
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c70f0c033c3000c303003c3c31
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00ccc3ef0f8cfe3337ccd3fc7ff1f037c32
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 1192173397
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cf1f3c4c0dc033c3100c3030f0c00f1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe30cfc3ef337c3230f80fe
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 488173597
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc70f0c0f3c3000c303003c3c31
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f0f8cfef3fbccdf0cbf0d0c34f0d3334c3e
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 552173597
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7c3100c3c30c0f00f1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330c33ef0c8c3ef0f8f3e
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 1128173597
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc7c0d33c7c3103c7cf10ff00fcc3f3c3000c3030c0f33fc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff3f3ccffe33cc3f3f0fbc3230f8fcdf3343cdff34cfe
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1192173597
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33ff8c3e0ffbffef3340f1333703c00c3c30f0c7c32
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 6184197217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdffc7c0dcfc70f10fc4ff1f0c4cf0f3c00f000c3c30c3c00f1
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf003c033c0cf00f33fbc3230f8fcd0f373cdff37cfe
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 20520197217
noncomputable def c1032tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03cfc3f3f003fc3f0f0000c3f0303c3c033f0
noncomputable def c1032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf37f0cd0cf340ff1fffc0f031003c4f0cd
noncomputable def c1032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1032tll c1032tlr
noncomputable def c1032trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff8303e0cffbffcd03f343fcd3ff37f032
noncomputable def c1032trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c1032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1032trl c1032trr
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1032t⟩
theorem c1032tll_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tll.values = true := by
  decide +kernel
theorem c1032tlr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tlr.values = true := by
  decide +kernel
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1032tll c1032tlr (by decide +kernel) c1032tll_closed c1032tlr_closed
theorem c1032trl_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trl.values = true := by
  decide +kernel
theorem c1032trr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032trr.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1032trl c1032trr (by decide +kernel) c1032trl_closed c1032trr_closed
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 2) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 23080197537
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff3f0fc0cff3f03c000c3f03003fc0f0fc
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400f103fc7fffc03ff03ffc3fff0f031
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1033tll c1033tlr
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc0fff0ffc3ffe0c0f833fef00fcfff23cfcbf3f23c3c8f3cd3ff37f032fc3cbfff2
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 23080197597
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf337c3100c3c30f0f00f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcffef3c8c3e0ffbffe
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 24872197217
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c3c30f0c4cf1
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30cf3e30fbc3e0cfbf3e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 25448197217
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff37c320f34ccdf334fcd0fc4cf1f3c7c3100c3c3003c7c0d
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ffff3c0ff0ff0fcccf3f3ccffef0f8cfec0ccff3
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 25512197217
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cf03ffff83fe3ff8cf3f0c8ccdf337c3100c3c3003c4c3e
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 104213297
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30003330c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c003030fc32c3c4ccdf334c3e
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 168213297
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0cf0c40f10c3330c00c3030f0c0f0c
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c330fbc3e030fccdf3c400d3337c32
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 232213297
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f0c30c730c00c3c300c30f0c
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30cc3e030fc32c3c4ccdf33403e
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 424213297
noncomputable def c1041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f33000c303330000c3f03000cc0f330
noncomputable def c1041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c7f0f1033c400f1fcc30f031fc0c4f0f1
noncomputable def c1041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c1041tll c1041tlr
noncomputable def c1041trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbfccdfc0c83ccd3c337f0cd03334fccd
noncomputable def c1041trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330c0cc33330cc0c30ccfbf33e0030fc0c3
noncomputable def c1041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1041trl c1041trr
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1041t⟩
theorem c1041tll_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tll.values = true := by
  decide +kernel
theorem c1041tlr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tlr.values = true := by
  decide +kernel
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c1041tll c1041tlr (by decide +kernel) c1041tll_closed c1041tlr_closed
theorem c1041trl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trl.values = true := by
  decide +kernel
theorem c1041trr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041trr.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1041trl c1041trr (by decide +kernel) c1041trl_closed c1041trr_closed
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 488213297
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43310c30f0c00c3c30f033f0c
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc3ec00c0c3f0c8cf203c4ccdf337cf2
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 552213297
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc030330cfffc03ff03ffc0f00c3cfc3f0f00cfc00f30000c3f0303c3c3f3f0
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33433cdfc034f3f13ffc4f0cd003c7ff0c3c0c43f0cfcc300f0c3fc300cf1
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccbff3203cc8f332fccc83f32fc0cbffcd3c0c83fcdfcf340fcd3ff343332
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc3f3f0fc3c300f0cc3c303f0fc0033030ff3fe0fcfbf0feffffbc0c3
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 744213297
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc3f030000c3303000cc03330
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1fc3c700f13c3c40cf1fc0c7f30c3c0c7330cf0c30330c3cc3000f1
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c1044tll c1044tlr
noncomputable def c1044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdfc337c0cd3c337fcf1cf3c4fcf1303340ccd
noncomputable def c1044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3300ccf33efccf8333e0c0fbf03ecccf800f3
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 808213297
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c31c03030c00c3c30003330c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330f803303cfccdc3c4c0d3337c32
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 872213297
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f330f80f3f3370f13337c32f0c4f0cfc3030c00c3c30cc300f1
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1064213297
noncomputable def c1047tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff03c0303ff0fcfc00ff03ffc3f0f00cfc00f30000c3f0303c3c0f3f0
noncomputable def c1047tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff13ffc40cf13c0c400f13cfc43f0c3fc33f30c0cc30f30c03c33ff0c
noncomputable def c1047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1047tll c1047tlr
noncomputable def c1047trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3efc3fbf0323ff37ffcd0c0fbf3cd03f3433cd3c337f0cd3cf343fcd
noncomputable def c1047trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fcfcff330fcfc3f303fccc0f3f03cffffefcff83ffef00cc03f3
noncomputable def c1047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1047trl c1047trr
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1047t⟩
theorem c1047tll_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tll.values = true := by
  decide +kernel
theorem c1047tlr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tlr.values = true := by
  decide +kernel
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1047tll c1047tlr (by decide +kernel) c1047tll_closed c1047tlr_closed
theorem c1047trl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047trl.values = true := by
  decide +kernel
theorem c1047trr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047trr.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1047trl c1047trr (by decide +kernel) c1047trl_closed c1047trr_closed
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1128213297
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f1f0c40f133c430c3c30c0c00c3c30f033f0c
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f333fbcfec0cfc3230f8ccdffc7c0df337c3e
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1320213397
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1003c4f031fc0c4f0f13cc33c3300cc300330000c3f03030cc3f30c
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03ffc0f0303cf33efccf83c0ffc0fbf0320c0f8f0cd3f3c7fcf1fc334333e
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 2) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 3880213397
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x19e6300022ac42d9e404f4bf239c9d013d3ba000016f7e48540014bd2ff2664e72774ef4ee839c9d000013201545c00036d000000921383000000000000c00b147000003000052c00d0305000050db92150
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x14b6e4859390052df92164e400007e484e15e63c40000203400006e484e1514b1400034074014b000005010000000031404552d4f4bdff06798d3d28ab719e63ef4a2adc154b7bd2f7fc0000084e0c501
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200634359689160) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x500000b0e00016484e2c3852d9ef4bfce5e63df4ef4a2f452d94f4bfce514b1400001c08b679d2f7e391005534bdf92d59e72ef4ef475679c80013d1d59e724f4ef4752d9e400db8e4798f7013d28bd
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xb679008ab28f2d9e74a2aca3c00050d03142f679c93d2876a99e72ef4a1daa00016ff2650bc52d9bdf93986005534bfcb6699e63ef4bf77e6798c0003c5b99e634f4bf77e14b6436e4e6199e7200021daa
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1460292294450) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1460292478045) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x34bfcef4ed3d3bd3bd004f4ef4bd3d2fef4a13d28bdf9036e47e485b921d2f7c00db0004c00d09213800080000c0000), (unpackWindows 9 3 6 0xb679679c99e6314b6401540052c52c5000140000), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200634359689160) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1460292294450) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1460292478045) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 9000213397
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51c328100012651c54054c97264401520000a040000003281015201c985131b80725b00000000060125380001800000ca3860131bc9725b0
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab93289ca988e4cbd22a62b932f480028e4ca272a4a0000e08002800048e015326522e4a988e4b95d2a62b92e574002b28e48e
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520576285) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca497200e4ca397260e4c5c96392c0018000), (unpackWindows 5 3 5 0x1531015254940028000), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520576285) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 10280213397
noncomputable def c1052tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc3fff0ffcc3f0f0ff3c3fc3000cc3f030000c030300f0c3f330
noncomputable def c1052tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ccff3303f0c3fc33ff0c0cc30f30cfc030fc0cff033f30c
noncomputable def c1052tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1052tlll c1052tllr
noncomputable def c1052tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc400f13ccc7f3313fcc43c313f0c4f031fff303031fc0c7fc31
noncomputable def c1052tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc0dfcc34fff1fffc7f00dff3c4f3f1fc3c40cf13f3c7f3f1
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1052tlrl c1052tlrr
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1052tll c1052tlr
noncomputable def c1052trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf0323ff37ffcd000cbfccd3cf37f0cd00334f0cd3f337f3cd
noncomputable def c1052trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fbfcf2fcfcbfff23fccbff32ff0c8f332fcccbf0f2
noncomputable def c1052trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1052trll c1052trlr
noncomputable def c1052trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfefcff83f3effcfbf0feff0f8333efc0f83c3e3f0fbf33e
noncomputable def c1052trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3ffc0f3cc3ff30f0303c3c0f0c03cf00ffc03cfc0f
noncomputable def c1052trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1052trrl c1052trrr
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1052t⟩
theorem c1052tlll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlll.values = true := by
  decide +kernel
theorem c1052tllr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tllr.values = true := by
  decide +kernel
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1052tlll c1052tllr (by decide +kernel) c1052tlll_closed c1052tllr_closed
theorem c1052tlrl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlrl.values = true := by
  decide +kernel
theorem c1052tlrr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlrr.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1052tlrl c1052tlrr (by decide +kernel) c1052tlrl_closed c1052tlrr_closed
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trll.values = true := by
  decide +kernel
theorem c1052trlr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trlr.values = true := by
  decide +kernel
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1052trll c1052trlr (by decide +kernel) c1052trll_closed c1052trlr_closed
theorem c1052trrl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trrl.values = true := by
  decide +kernel
theorem c1052trrr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trrr.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1052trrl c1052trrr (by decide +kernel) c1052trrl_closed c1052trrr_closed
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 15400213397
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc400f1fc0c433313ccc4f30cfcc33f00c000c3f0300cc30f031
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff03f030fc3c3ffc3c8303efc337f0323c3c8f03f
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 104213497
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c31c0f033c00c3030f0c333c
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc3e300ccc3f337c3233c7cf13334c3e
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 168213497
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c4f0313ccf3f33cfc0c4033000cf0f030000c03030fc0c0333c
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c3fc30c333e0c0fbf03e0c30cf0cdfc33400cd30037c00d0c337f032
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 232213497
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c30c733c00c3c300cf0f3c
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc3e330fc32c3c4ccdf33703e
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 424213497
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fc323337ccd30fbf3cf0c433c00c3c303cf00f1
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
