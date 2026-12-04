import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2916M : Machine 4 := unpackMachine4 9730316677
noncomputable def c2916tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bd9d996db0af670c5b6c2bd98196db0af670dc36c2bd9db70db0af67065b6c2bd98070db0af6767436c0002800058c00000000600e928000180af6600036c2bd98370db0
noncomputable def c2916tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9980705ec026767417b0002db70de0000b0dc3782bd9c370de0af676dc3780002d9d0de0000a0dc3780099c316db80267065b6e0099d996db8af6601c3782bd98370de0
noncomputable def c2916tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41206508984) c2916tlll c2916tllr
noncomputable def c2916tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b2ce9c100138b3a7040006e1b81500018b3a0540003a1b81501563862c740003a182810001b860a05674800028102670dc17b0099db705ec0000000ca056748003815
noncomputable def c2916tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x138b6e13575ee2db84d5d7bb86e134004b2db84d5d7acb6e13575e801b84d5d7a386e134004b2ce84d0012e86e704004ee1b9c100138b3a13575eba1b84d
noncomputable def c2916tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222752705) c2916tlrl c2916tlrr
noncomputable def c2916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41208448492) c2916tll c2916tlr
noncomputable def c2916trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175ee2cc9d95d7a386276575eee0c9d95d7a383276575eba0c9d95d7acb32765335e2ccb554cd7b862d55335ee0cb554cd63832d55335ba0cb554cd6cb32d5575e800c9d9
noncomputable def c2916trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ace000120c00059d04834cd7b86eb09335b2dbac24cd78b6eb09335801bac24cd6386eb09335b2ceac201560000e093358003ac24cd78b3ab09335ba1bac2
noncomputable def c2916trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1606030559705) c2916trll c2916trlr
noncomputable def c2916trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26bad996ebb9aeb0c5baee6ba8196ebb000b0c59cbc099c31672f9aeb065baec099819672f02670659cbc00059d0c279aea000183cab38070c2700016dc309c099d99672f
noncomputable def c2916trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aeb0dc31de6badb70c779aeb66599be6bac31666f9aea0dc31de6badb7066f9aea06599be6ba837066f9aea01c19be6bad9d066f9aeb0dc19be6bac19666f
noncomputable def c2916trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661403330159) c2916trrl c2916trrr
noncomputable def c2916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70714499) c2916trl c2916trr
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320031406933) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 27 3 5 0x18b6d96dee1b7436386c00dee181c310c5accb4196032d6dc21b80370b3a001c316732cec598cb337063a0c1c1800300018000), (unpackWindows 10 3 5 0x175ecd75026699ac055ace90012559c0028000), c2916t⟩
theorem c2916tlll_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tlll.values = true := by
  decide +kernel
theorem c2916tllr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tllr.values = true := by
  decide +kernel
theorem c2916tll_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41206508984) c2916tlll c2916tllr (by decide +kernel) c2916tlll_closed c2916tllr_closed
theorem c2916tlrl_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tlrl.values = true := by
  decide +kernel
theorem c2916tlrr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tlrr.values = true := by
  decide +kernel
theorem c2916tlr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222752705) c2916tlrl c2916tlrr (by decide +kernel) c2916tlrl_closed c2916tlrr_closed
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41208448492) c2916tll c2916tlr (by decide +kernel) c2916tll_closed c2916tlr_closed
theorem c2916trll_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trll.values = true := by
  decide +kernel
theorem c2916trlr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trlr.values = true := by
  decide +kernel
theorem c2916trl_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1606030559705) c2916trll c2916trlr (by decide +kernel) c2916trll_closed c2916trlr_closed
theorem c2916trrl_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trrl.values = true := by
  decide +kernel
theorem c2916trrr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trrr.values = true := by
  decide +kernel
theorem c2916trr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661403330159) c2916trrl c2916trrr (by decide +kernel) c2916trrl_closed c2916trrr_closed
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70714499) c2916trl c2916trr (by decide +kernel) c2916trl_closed c2916trr_closed
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 2) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320031406933) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 12290316677
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4d32edd9001339bb764004e66edd959d2000dc5567480002810000000ca04004da8cdc102774cce6e009dce739b8027799ce6e0002800058c00000000600e9280001800276eb532c009dda999b8
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bad462f000199bac9c000532eb272ace01bac9c0005a8c8170156375a87c0004e6eb270001375920cab380004830001464120c004da9976d001399cddb4004d33376d01560000e0800065d6483
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290221421) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a991baceb52999e6739ce74cbb3374e6e00dd6a300018000), (unpackWindows 6 3 5 0x55ace90012559c0028000), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290221421) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 16130316677
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0c8ccdf337c3333c7c3103c4c3c00c3c30f0f3cf1
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 17410316677
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0cccf2f3cbc3ff3340f13334c3c00c3c30f0c7c32
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 18690316677
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 22530316677
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccdfc3340ccd0f3c430f1033c4f0cdfc0c4333c3ccf0303c000c3f0303c0f000f1
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfc0333fc0fc333fff3cbf0f23f3cbf032ff334f0323c3cbf033
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 2) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 2) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 2) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 25090316677
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4dad6b5501560000e08004d66db45001336dad54004b6d6b5559d20000a04000000328100000000600e928000180000a00016316748003715
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaeacdabc0004db6aa70000db5aa9c0005ad6aa7000159b625c0558dd599f000136c520c00036d548300016b5520cab3806eaa7
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735378932867) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad66dad36d86eabab300dd59b40018000), (unpackWindows 5 3 5 0xab59d2559c0028000), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 2) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 2) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 2) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735378932867) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 25090356677
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3100c3c3030f00f1
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 773572677
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31cff0ffcfff0c3c00c3c30c0f03fc
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338c32c3c4cfdf3f7c32
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 776772677
noncomputable def c2925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f33f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c2925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c7c3103c4ffcf3f03fccff3ffc
noncomputable def c2925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2925tll c2925tlr
noncomputable def c2925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c2925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f338fceff3bc0e3ff7ffdf0c8cce
noncomputable def c2925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2925trl c2925trr
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tll_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tll.values = true := by
  decide +kernel
theorem c2925tlr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tlr.values = true := by
  decide +kernel
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2925tll c2925tlr (by decide +kernel) c2925tll_closed c2925tlr_closed
theorem c2925trl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925trl.values = true := by
  decide +kernel
theorem c2925trr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925trr.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2925trl c2925trr (by decide +kernel) c2925trl_closed c2925trr_closed
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 779972677
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c43fc00c3c3030f33fc
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33333bcce30cfc3233f7cfd00cb00e
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 792772677
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x59d2000e654002d2947ad0000000ca04002d28f6ac59d20000a0400051e328101563a3ee70002d28f58c00014a3e250000528f18000000000600e928000180000a0001630ab38073ca4
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x167c8003a4e2ace000120c056d294a3e00223a528f8055d294a3e00234a528f8abb8074a3e01563a528f8ab380747e500014a51f140558e947dd01560000e080568e94a3e
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757680053) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x294a0e9400e94a3c0018000), (unpackWindows 5 3 5 0xab59d2559c0028000), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 2) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757680053) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 795972677
noncomputable def c2928tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ef23932f40fbcde4cbd03ef23bdef20fbcb2f7bc83ef37bdef20fbc8003bc83ef201def20002800058c00000000600e9280001802ace01bfa90fbcc997bc8
noncomputable def c2928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7dc994cb101f601ddf9407d8ef2cb101f6cbcb2c407ddef2cb10000000ca056748003795000ecbbfbb0003deefeec59d20000a0407d8072cb1
noncomputable def c2928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955186924) c2928tll c2928tlr
noncomputable def c2928trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x59fa000e4f807e807793e015639328780005e4ca1e000b26518b8000519038200012650e0807ddef77e501f63bddf9407db2f77e501560000e08000328c816
noncomputable def c2928trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e4cdd3000f793374c003def26762ace000120c003b28cdc32ace01c99d80038ef267601fa3bde4f807eb2f793e01fb7bde4f8003b2f2676
noncomputable def c2928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34034252094) c2928trl c2928trr
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33765816293) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x17bdd97b8ef7932e01de4ca5ef265e43bc8039328cbc9839300018000), (unpackWindows 7 3 5 0x3ec055ace92ace001c0028000), c2928t⟩
theorem c2928tll_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tll.values = true := by
  decide +kernel
theorem c2928tlr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tlr.values = true := by
  decide +kernel
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955186924) c2928tll c2928tlr (by decide +kernel) c2928tll_closed c2928tlr_closed
theorem c2928trl_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trl.values = true := by
  decide +kernel
theorem c2928trr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928trr.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34034252094) c2928trl c2928trr (by decide +kernel) c2928trl_closed c2928trr_closed
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 2) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33765816293) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 805572677
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef3f40f133f7c32fff03fc3ff0c3c00c3c30f0f3c31
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 808772677
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 811972677
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0c8cfdf3f7c3ef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 821572677
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 824772677
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3130f0cfc00c3c300fc03fc
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffefff7c32f3f43fd3ff7c3e
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 773580677
noncomputable def c2934tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f30fc33f303c00c3030f0c0c3c
noncomputable def c2934tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f13ff3ffcf0c70f1
noncomputable def c2934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2934tll c2934tlr
noncomputable def c2934trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3fc7ff133f43fd
noncomputable def c2934trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccef0c8c0ef03bcce
noncomputable def c2934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2934trl c2934trr
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2934t⟩
theorem c2934tll_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tll.values = true := by
  decide +kernel
theorem c2934tlr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tlr.values = true := by
  decide +kernel
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2934tll c2934tlr (by decide +kernel) c2934tll_closed c2934tlr_closed
theorem c2934trl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934trl.values = true := by
  decide +kernel
theorem c2934trr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934trr.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2934trl c2934trr (by decide +kernel) c2934trl_closed c2934trr_closed
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 776780677
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c40f1c0c7c31c3c4ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcceff3bc323ff7ffdf0383fd33f7cfd03f4ff1ffc703dc3f73fd
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 779980677
noncomputable def c2936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff0cfc00c3c3030f3cfc
noncomputable def c2936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c2936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2936tll c2936tlr
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffce30cc3cec33bccecf3bc0e003b00ec0c8ffdfff4032f0c80ce
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2936t⟩
theorem c2936tll_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tll.values = true := by
  decide +kernel
theorem c2936tlr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tlr.values = true := by
  decide +kernel
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2936tll c2936tlr (by decide +kernel) c2936tll_closed c2936tlr_closed
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 792780677
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a4d79500015935e5400055af2810000000ca0400049af28159d2000de54002d64d8bc000b7ab62f0002800058c00000000600e928000180000b29362f16748000281
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162fbd64d8ab380004830163294a4d8058d65293601637aca4d8002d6526c5000b7ac9b14002bef56ad015637dea74ab3806fba5000b2949b140558000382
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99276693) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x37ddf7adeb2aca52948037deadac9b29340018000), (unpackWindows 5 3 5 0xab59d2559c0028000), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99276693) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 795980677
noncomputable def c2938tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15b461559077dd65b45b581df7518596d6000050d18556400016164d551077dd00345b580000000000c007245000003000001400002c3077dd45b45b58
noncomputable def c2938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x77c345674e400006d18591d14b1c00d18494000546164d2d2c724000344540000859351150000000031404000064d445010000118591404014b0d18591d
noncomputable def c2938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 195476846544129) c2938tll c2938tlr
noncomputable def c2938trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1958e4858014b000007020000163921c080000456392160077e165b45d4000745b4617d0077e165674e401df0d16d1750077db45b45d4000765b4617d
noncomputable def c2938trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x765639f4b0055596d15a1852c7000009030001d158e7d2c015500345686000143456395800056d158e560001616563958015545b45686
noncomputable def c2938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1465759716918) c2938trl c2938trr
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2059119467833) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1b4610d186165b6d16c345b4616616566d158345665b4516d100345958e4563a164d0000c0000), (unpackWindows 7 3 6 0x1df0052cb1c914b1c0007000140000), c2938t⟩
theorem c2938tll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tll.values = true := by
  decide +kernel
theorem c2938tlr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlr.values = true := by
  decide +kernel
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 195476846544129) c2938tll c2938tlr (by decide +kernel) c2938tll_closed c2938tlr_closed
theorem c2938trl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trl.values = true := by
  decide +kernel
theorem c2938trr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trr.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1465759716918) c2938trl c2938trr (by decide +kernel) c2938trl_closed c2938trr_closed
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2059119467833) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 805580677
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c31f0f0cfc00c3c3030f3cfc
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 808780677
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 811980677
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 821580677
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f133f3cfc00c3c3030f0ffc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 824780677
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 773588677
noncomputable def c2944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fcf0c40f130f3c3c00c3030f0c00fc
noncomputable def c2944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3ce3f3bfcef0c8c0ef3c4cfdf3f43ce
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2944t⟩
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  decide +kernel
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 779988677
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f3bfce30cc3ce00380cec33b3ce
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 795988677
noncomputable def c2946tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f7798fb36167480002813f76e63b320fddf98ecc83f7638fb360fddb1d9ac43f771f66b10002800058c00000000600e9280001803f76000eb10fdd818ecc8
noncomputable def c2946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11f58e080004bd638201fac74b7e4055800038200016748e0807e8071df901faecc77e407eb1d98ed59d2000e25407ec7d6db901fb1f663b407efb31df9
noncomputable def c2946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2946tll c2946tlr
noncomputable def c2946trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeeeae63999bbbaf98e6663f76c731d58fddc7cc756eeea0639998ab38071f26000b1f59cb8000663eb1e0001eb3a4580558e3eb1e0000e97ac78fdd800c756
noncomputable def c2946trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf98fbb6c003ba5eedb2ace000120c003faceecb000e38fbb6c003bb31f76000fecc7dd807eb98e96eeeeb98f999807e818e96e01fbe63a5b8003b1d2f76
noncomputable def c2946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4104527275622) c2946trl c2946trr
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4104512341518) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0xe97b31f0e3e8fb2c7663eb31d2f662ecc4038facef31ce6380c747cc639800300018000), (unpackWindows 8 3 5 0x1fa7eec055ace92ace001c0028000), c2946t⟩
theorem c2946tll_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tll.values = true := by
  decide +kernel
theorem c2946tlr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tlr.values = true := by
  decide +kernel
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2946tll c2946tlr (by decide +kernel) c2946tll_closed c2946tlr_closed
theorem c2946trl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946trl.values = true := by
  decide +kernel
theorem c2946trr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946trr.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4104527275622) c2946trl c2946trr (by decide +kernel) c2946trl_closed c2946trr_closed
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4104512341518) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 805588677
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef0fbcfdf0c83fe03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 808788677
noncomputable def c2948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc33f0c83fe3ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2948t⟩
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  decide +kernel
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 811988677
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fef3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 821588677
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffc30f0cfc00c3c300fc3cfc
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffef0f8cfe33f7cfdf0cbcfe
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 5890396677
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00cfc33003f0cf
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 8450396677
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fdfc0c400f13fcf00f3c0fcf3ff3c3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff00f3c33c33cffcfc833f23cfc8f0f23c0cbf032fc3cbf033
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 18690396677
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 1032708677
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f1c0370313ff3ffc03c7cfc0ff0c3c00c0c3033f33fc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfccef038ccef0cf3323ccbc32c334c320ccbf32
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 1032716677
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f03cfccf3f0fcfccc0f0f0fc000c330300c0f3f0fc
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff30efc0ccf3333c0cbf00e003c7c0f1f0334f30e
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 1032772677
noncomputable def c2956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c2956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2956tll c2956tlr
noncomputable def c2956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c2956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff38ccefff7c32f03bcce
noncomputable def c2956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2956trl c2956trr
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2956t⟩
theorem c2956tll_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tll.values = true := by
  decide +kernel
theorem c2956tlr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tlr.values = true := by
  decide +kernel
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2956tll c2956tlr (by decide +kernel) c2956tll_closed c2956tlr_closed
theorem c2956trl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956trl.values = true := by
  decide +kernel
theorem c2956trr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956trr.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2956trl c2956trr (by decide +kernel) c2956trl_closed c2956trr_closed
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 1032780677
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32f0380fdcfc4ff1ffc70fd
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 1032796677
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0310fff0fffcffff0f0fc000c330300c0f3f0fc
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcff0333cfccf3cef03f4f032fc03bf3ce
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 1039052677
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f0c3c00c0cf0f3c00fc
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303bc0ec0cffcd0f373cd3f37c32
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 1039060677
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfc00c40f1f3c0c3c00c0c3033c0cfc
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc32f03b033cf34fcd03370cd0f37fcd
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 1039100677
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318e2810000c8b8a04002c6318b82ae60026b600000003281000b56322e0002b1918b800000000600002800058c01560026670002b2318b8
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cec000120c05580003822ae60002c98ab38000483000118c5c54002a6ac62d00015631c5400031917150000c8c5c54055813564d
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73589377) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x26b18c5918b1914d5956300048000), (unpackWindows 4 3 5 0x2ae602ac0028000), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 2) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73589377) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 1039132677
noncomputable def c2962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc33f0c8ffdfff7c0e03c4cfcf3f3cf000c0cf030f03fd
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2962t⟩
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  decide +kernel
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 1039140677
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c0c3c
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0cbc0ec0ccffd33f7cfd0ff7ffd
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 1048692677
noncomputable def c2964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef0ccc323037c0df0c8cfcf3f0c3c00c003cf0f00f1
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2964t⟩
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  decide +kernel
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 1048772677
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303bc0ef0f403d30f7c3203c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 1048780677
noncomputable def c2966tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4fcfc0cff0f3fc0c3f0f0fc000c0303c0f0f03cfc
noncomputable def c2966tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0ccf4f33d003f43c3d03fc4303d3c0f4fc3d
noncomputable def c2966tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2966tll c2966tlr
noncomputable def c2966trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bf00e3f03bfc0e3f0c8f3320f3f403fd3c0c8f00e
noncomputable def c2966trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf3ff0cff333fc3cffcce3c33bf0ce3f33bf033
noncomputable def c2966tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c2966trl c2966trr
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2966t⟩
theorem c2966tll_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tll.values = true := by
  decide +kernel
theorem c2966tlr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tlr.values = true := by
  decide +kernel
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2966tll c2966tlr (by decide +kernel) c2966tll_closed c2966tlr_closed
theorem c2966trl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966trl.values = true := by
  decide +kernel
theorem c2966trr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966trr.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c2966trl c2966trr (by decide +kernel) c2966trl_closed c2966trr_closed
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 8735044677
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e30cbc32f0cccfcf3f0c3c00c003cf0f00f1
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 11295044677
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f3f00f10fc40fc00c00f030f0cfc
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc00f303c0330038c0ef038c33
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 12575044677
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cfc0e00cc00f0fc7cfc03c4c3c00c00f033f3c32
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 21535044677
noncomputable def c2970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff03bc32303bc3303c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2970t⟩
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  decide +kernel
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 24095044677
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cbcf2f0c80f10fc7f323ff0cfcf3f0c3c00c00f03cf3ffc
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3ccc3f0cffc330cccccefc380cef33bf33
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 25375044677
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3bff2f03bf320fc7c32f3cbffcf3f0ffc3cf00300fc0c3c33f00f1
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ff3cffcef0cff330fccf3f
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 1061508677
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd03c4ccd0ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf33ff8cfef3fbffe3cfbc3e0cfbc323f37fcd0ccbf3e
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 1061572677
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c3030f0cfc
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3203c4cfdf3f7c3e
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 1061580677
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 1061588677
noncomputable def c2976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2976t⟩
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  decide +kernel
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 1064708677
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf3efcfbc3e3337ccdf0c833e
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 1064772677
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 1064780677
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f133f3cfc00c3c3030f0ffc
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 1064788677
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef0fbcfdf0c83fe03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 1080708677
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c803320333403cd03f340ffc003c4f0fc000c0303c00ff0f0cd
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcff0330c3cc3cf30f3f833fefc0f8333e0c3f83ffe
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 1080772677
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffef0cbc3e0ff4ffdfff4cfe
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 1080780677
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc7cfc00c0c3c33f0ffc
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc320ff4ffdfff7c3e
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 6203844677
noncomputable def c2984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff0c3c00c00f0c3c0cfc
noncomputable def c2984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fcbff10fc73f13fc7c32
noncomputable def c2984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2984tll c2984tlr
noncomputable def c2984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff8033f0cf3fe33fbcfe0ff8ffe
noncomputable def c2984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2984trl c2984trr
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2984t⟩
theorem c2984tll_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tll.values = true := by
  decide +kernel
theorem c2984tlr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tlr.values = true := by
  decide +kernel
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2984tll c2984tlr (by decide +kernel) c2984tll_closed c2984tlr_closed
theorem c2984trl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984trl.values = true := by
  decide +kernel
theorem c2984trr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984trr.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2984trl c2984trr (by decide +kernel) c2984trl_closed c2984trr_closed
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 12603844677
noncomputable def c2985tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff0f3c00c00f030f0cfc
noncomputable def c2985tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3efcf83f2f0cbf32f3cbff2
noncomputable def c2985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2985tll c2985tlr
noncomputable def c2985trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccfcf3ffcc0330ff8ffefffbc33
noncomputable def c2985trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2985trl c2985trr
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2985t⟩
theorem c2985tll_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tll.values = true := by
  decide +kernel
theorem c2985tlr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tlr.values = true := by
  decide +kernel
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2985tll c2985tlr (by decide +kernel) c2985tll_closed c2985tlr_closed
theorem c2985trl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985trl.values = true := by
  decide +kernel
theorem c2985trr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985trr.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2985trl c2985trr (by decide +kernel) c2985trl_closed c2985trr_closed
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 15163844677
noncomputable def c2986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff00f1f0c8cfc00c0c3cf0f3cfc
noncomputable def c2986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2986t⟩
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  decide +kernel
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 25403844677
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffe33fbcfe0ffbc33
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 4927044677
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3fb03e0fc7c32f0fbffc0ff0ffc33f00300fc0c3cf3f00f1
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cff3ffcfccff3cfc3333ccffe0ffb3fefff83f3
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 6207044677
noncomputable def c2989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c2989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fc3e3fc7ff1f0c8033
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2989t⟩
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tl.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989tr.values = true := by
  decide +kernel
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 8767044677
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033c00c0c3cf0f0f3c
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3ef0c8cf2f3cbc33
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 11327044677
noncomputable def c2991tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc3cf0cfc00c03f030f3cfc
noncomputable def c2991tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbcf2f0c8332fccbff2
noncomputable def c2991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2991tll c2991tlr
noncomputable def c2991trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccc0f333cfffe33fbcfe3ffbc33
noncomputable def c2991trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cfffcfc0ffc3cccf
noncomputable def c2991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2991trl c2991trr
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2991t⟩
theorem c2991tll_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tll.values = true := by
  decide +kernel
theorem c2991tlr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tlr.values = true := by
  decide +kernel
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2991tll c2991tlr (by decide +kernel) c2991tll_closed c2991tlr_closed
theorem c2991trl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991trl.values = true := by
  decide +kernel
theorem c2991trr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991trr.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2991trl c2991trr (by decide +kernel) c2991trl_closed c2991trr_closed
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 12607044677
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbff2f0fbf320fc7c32f3cbffcf3f0ffc3cf003003c0c3c33f00f1
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0fffcc00ffccfffe00cfc33f3cfc0f
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 21567044677
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0c8ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffffbc3333fbcfe3ff8cff
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 24127044677
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f30ff8ffefff8cff
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 25407044677
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4cfc00c03f030f3cfc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3fbffef0cccff
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 1141468677
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ccdfff3cfc3ff00f130f0ff0ffc3cf000c0cf00fc0cfc
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fec3fbcfecffb03ef0fbfcd0f34fcdf0c80fe
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 2370292677
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c303030f033c
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cfc32f3c4ccdf334cf2
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 3650292677
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccc0f0033cf0cf3f330000c330303ccc0303c
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c337ccf1f033400f13ccf3f33cf00c7c0f1
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c2998tll c2998tlr
noncomputable def c2998trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f20c3cb30f23c3cbfccd0f3373ccd3f334f032
noncomputable def c2998trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3ff033cf3c8fcf2ff3c8f00f
noncomputable def c2998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2998trl c2998trr
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998trl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trl.values = true := by
  decide +kernel
theorem c2998trr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998trr.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2998trl c2998trr (by decide +kernel) c2998trl_closed c2998trr_closed
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
