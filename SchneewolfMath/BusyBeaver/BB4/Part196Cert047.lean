import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c3619M : Machine 4 := unpackMachine4 16523855217
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbc0d00c83f2c3c4cf100c303003c7cf1
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce30cccff0f3b3ce00380cec338fce
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 16587855217
noncomputable def c3620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f0340320fc8cf1f3c40f100c3030c3c4c0d
noncomputable def c3620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cc0ffc3ff3ce3f3b0ce00380ce0f3bfce
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3620t⟩
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tl.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tr.values = true := by
  decide +kernel
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 15375055217
noncomputable def c3621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c0df0343f2c3c4cf100c303003c7cf1
noncomputable def c3621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcfceffc83cecf3bfce
noncomputable def c3621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3621tl c3621tr
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3621t⟩
theorem c3621tl_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tl.values = true := by
  decide +kernel
theorem c3621tr_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tr.values = true := by
  decide +kernel
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3621tl c3621tr (by decide +kernel) c3621tl_closed c3621tr_closed
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 15381455277
noncomputable def c3622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3c03403f20cf3800f1000c3c03003c30f0f1
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3622t⟩
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 2) c3622t.values = true := by
  decide +kernel
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
noncomputable def c3623M : Machine 4 := unpackMachine4 15381455477
noncomputable def c3623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400f13c3c7f0f10fcf0ff3c000c3c03003cf3ff3c
noncomputable def c3623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff3ce0c3fcf0fffcfc833ce00fc833f23cfc8f3ce
noncomputable def c3623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3623tl c3623tr
noncomputable def c3623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3623t⟩
theorem c3623tl_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tl.values = true := by
  decide +kernel
theorem c3623tr_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623tr.values = true := by
  decide +kernel
theorem c3623t_closed : every (GhostNGram.checkLocal c3623M c3623S 2) c3623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3623tl c3623tr (by decide +kernel) c3623tl_closed c3623tr_closed
noncomputable def c3623 : VerifiedNonhalting4 := ⟨c3623M,
  GhostNGram.check_neverHalts c3623M c3623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3623t_closed)⟩
noncomputable def c3624M : Machine 4 := unpackMachine4 15384655277
noncomputable def c3624tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04078800040d3c6c006f3c0f1b037bcf03c6dbdef3c0f146f7974c002c01cf3c0f14000374c00000000600f1400001803c500de5d3000b6f33cf0
noncomputable def c3624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78837cb5501e3bdf2d54f14000a6b93c500da9ae4f146f6a6b98d62006f6a6358837bda9000199f2c7407880039a18d6200036a6358ef7bda9
noncomputable def c3624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15190813) c3624tll c3624tlr
noncomputable def c3624trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01cf918003ef33e468a1c0001438078814daa201e3b536a88078ef3346500000194e08078ef799d9000199e676407883799d901e201cd1940004f33382
noncomputable def c3624trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e798cf000f99e633cf1a800a8b73c6a0daa2dcf1aef6a8b78a1c0ded59a2876f7b5663c6a0def918f1aef7be468a1c006d5980038003897
noncomputable def c3624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037905804870) c3624trl c3624trr
noncomputable def c3624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15178201) c3624tl c3624tr
noncomputable def c3624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x37bd837b0037bde41bce6791cf3bccc039ef6a06d400280018000), (unpackWindows 5 3 5 0x1e3501e278a00038000), c3624t⟩
theorem c3624tll_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tll.values = true := by
  decide +kernel
theorem c3624tlr_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tlr.values = true := by
  decide +kernel
theorem c3624tl_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15190813) c3624tll c3624tlr (by decide +kernel) c3624tll_closed c3624tlr_closed
theorem c3624trl_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624trl.values = true := by
  decide +kernel
theorem c3624trr_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624trr.values = true := by
  decide +kernel
theorem c3624tr_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037905804870) c3624trl c3624trr (by decide +kernel) c3624trl_closed c3624trr_closed
theorem c3624t_closed : every (GhostNGram.checkLocal c3624M c3624S 2) c3624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15178201) c3624tl c3624tr (by decide +kernel) c3624tl_closed c3624tr_closed
noncomputable def c3624 : VerifiedNonhalting4 := ⟨c3624M,
  GhostNGram.check_neverHalts c3624M c3624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3624t_closed)⟩
noncomputable def c3625M : Machine 4 := unpackMachine4 15384655477
noncomputable def c3625tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf140e797cc8a193ccf2a0f1400037ccac50000df322860000ca800000000600f140000180ac5000006022860073ca8
noncomputable def c3625tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac6d3ccf3a000b4f33ce83c6d3ccf3a0f1b0073ce83c5199e5f32b1466797cc002c01cf3a2b1b0073ce8
noncomputable def c3625tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960321386444) c3625tlll c3625tllr
noncomputable def c3625tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b140e799b13c5000666c6b1400199b13c5039e66c407880039a101e200010340000e7ab1d000199eac7635880039a1
noncomputable def c3625tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e239ead54f14666a63dac5199a98f4f140e6a63dac5199e66c4f14000a63dac5000298f6b140e6a63d
noncomputable def c3625tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036268313009) c3625tlrl c3625tlrr
noncomputable def c3625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3625tll c3625tlr
noncomputable def c3625trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23588000465000199e6764078e6799d98d6399e67640788e799d901e399ead56358e67ab55000039e67663588e799d9
noncomputable def c3625trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d620ccea8a287800050e01e20ccea8800000653828d6201cd194078cf334658d633ccd1940004f33382
noncomputable def c3625trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346944613) c3625trll c3625trlr
noncomputable def c3625trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2287cf335663c6b3ccf51ab1acf33d468a1e01cd59ab1a8073d468d633ccea880038073d463c6a01cf518003cf33d46
noncomputable def c3625trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac6b99e633c003e6798cf3c6b99e633cf1a8e798cf3c6a006633eb1a80198cf000e39e633eb1a8e798cf
noncomputable def c3625trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538583) c3625trrl c3625trrr
noncomputable def c3625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32429521570) c3625trl c3625trr
noncomputable def c3625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428953406293) c3625tl c3625tr
noncomputable def c3625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e473c80199e6601cc0018000), (unpackWindows 8 3 5 0xac6a78d635880f1ac5078a00038000), c3625t⟩
theorem c3625tlll_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tlll.values = true := by
  decide +kernel
theorem c3625tllr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tllr.values = true := by
  decide +kernel
theorem c3625tll_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960321386444) c3625tlll c3625tllr (by decide +kernel) c3625tlll_closed c3625tllr_closed
theorem c3625tlrl_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tlrl.values = true := by
  decide +kernel
theorem c3625tlrr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tlrr.values = true := by
  decide +kernel
theorem c3625tlr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036268313009) c3625tlrl c3625tlrr (by decide +kernel) c3625tlrl_closed c3625tlrr_closed
theorem c3625tl_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3625tll c3625tlr (by decide +kernel) c3625tll_closed c3625tlr_closed
theorem c3625trll_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trll.values = true := by
  decide +kernel
theorem c3625trlr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trlr.values = true := by
  decide +kernel
theorem c3625trl_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346944613) c3625trll c3625trlr (by decide +kernel) c3625trll_closed c3625trlr_closed
theorem c3625trrl_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trrl.values = true := by
  decide +kernel
theorem c3625trrr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trrr.values = true := by
  decide +kernel
theorem c3625trr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538583) c3625trrl c3625trrr (by decide +kernel) c3625trrl_closed c3625trrr_closed
theorem c3625tr_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32429521570) c3625trl c3625trr (by decide +kernel) c3625trl_closed c3625trr_closed
theorem c3625t_closed : every (GhostNGram.checkLocal c3625M c3625S 2) c3625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428953406293) c3625tl c3625tr (by decide +kernel) c3625tl_closed c3625tr_closed
noncomputable def c3625 : VerifiedNonhalting4 := ⟨c3625M,
  GhostNGram.check_neverHalts c3625M c3625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3625t_closed)⟩
noncomputable def c3626M : Machine 4 := unpackMachine4 15579855217
noncomputable def c3626tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x790db67463ca201b6cbab28806db2e000036d9c7800000653820000db38e08003806db2e01d6000da84075800040d945600010362b4000018000000000600eb400001800000000ca0651580036a1
noncomputable def c3626tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5a8db693b01ea36da4ecf5a8db693baca2000d6dc00380035973ca2000d6dc0038db693b3d6401b636ab5ab6ceaca01e401b636807ab6ceacaad6436d9d18003b6ceaca3d6adb3ab2ab59006d8da
noncomputable def c3626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054697285446) c3626tl c3626tr
noncomputable def c3626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b6c01b40018000), (unpackWindows 12 3 5 0xad6a7ad407ad6b23d6403cab289e51945603ac0038000), c3626t⟩
theorem c3626tl_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626tl.values = true := by
  decide +kernel
theorem c3626tr_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626tr.values = true := by
  decide +kernel
theorem c3626t_closed : every (GhostNGram.checkLocal c3626M c3626S 2) c3626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054697285446) c3626tl c3626tr (by decide +kernel) c3626tl_closed c3626tr_closed
noncomputable def c3626 : VerifiedNonhalting4 := ⟨c3626M,
  GhostNGram.check_neverHalts c3626M c3626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3626t_closed)⟩
noncomputable def c3627M : Machine 4 := unpackMachine4 15643855217
noncomputable def c3627tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf08006da2e000036d1c78003806da2e00000194e0a10580036a19c16000da84000368e3829c160001034075800040d841600010360b4000018000000000600eb400001800000000ca0407580036a1
noncomputable def c3627tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x84e601b614e739806d85301e001b614e73800035b7000e36d20ecf09806d8533c20000d6de7398db49c2000e000d65cf098db49c29ce001b68b80780db49c284e636d270a13800035b7
noncomputable def c3627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282775566894) c3627tl c3627tr
noncomputable def c3627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b6801b40018000), (unpackWindows 12 3 5 0x9ce709ccf09ce7084e078400784e0b841603ac0038000), c3627t⟩
theorem c3627tl_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627tl.values = true := by
  decide +kernel
theorem c3627tr_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627tr.values = true := by
  decide +kernel
theorem c3627t_closed : every (GhostNGram.checkLocal c3627M c3627S 2) c3627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282775566894) c3627tl c3627tr (by decide +kernel) c3627tl_closed c3627tr_closed
noncomputable def c3627 : VerifiedNonhalting4 := ⟨c3627M,
  GhostNGram.check_neverHalts c3627M c3627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3627t_closed)⟩
noncomputable def c3628M : Machine 4 := unpackMachine4 15835855217
noncomputable def c3628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f0f1033c4fff1f0fc3cff0000c3c03003cc000f1
noncomputable def c3628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0ff383f030c3fc0f0e3fc340c3200fc833ce
noncomputable def c3628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c3628tl c3628tr
noncomputable def c3628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3628t⟩
theorem c3628tl_closed : every (GhostNGram.checkLocal c3628M c3628S 2) c3628tl.values = true := by
  decide +kernel
theorem c3628tr_closed : every (GhostNGram.checkLocal c3628M c3628S 2) c3628tr.values = true := by
  decide +kernel
theorem c3628t_closed : every (GhostNGram.checkLocal c3628M c3628S 2) c3628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c3628tl c3628tr (by decide +kernel) c3628tl_closed c3628tr_closed
noncomputable def c3628 : VerifiedNonhalting4 := ⟨c3628M,
  GhostNGram.check_neverHalts c3628M c3628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3628t_closed)⟩
noncomputable def c3629M : Machine 4 := unpackMachine4 15899855217
noncomputable def c3629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0d3fc34fff13c3c4fcf13c037c3f0f3fc3cc30000c3c030f3cc000f1
noncomputable def c3629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff0c00c3c030fc0c0f0e0cf38000e030c803f2030383fce
noncomputable def c3629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3629tl c3629tr
noncomputable def c3629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3629t⟩
theorem c3629tl_closed : every (GhostNGram.checkLocal c3629M c3629S 2) c3629tl.values = true := by
  decide +kernel
theorem c3629tr_closed : every (GhostNGram.checkLocal c3629M c3629S 2) c3629tr.values = true := by
  decide +kernel
theorem c3629t_closed : every (GhostNGram.checkLocal c3629M c3629S 2) c3629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3629tl c3629tr (by decide +kernel) c3629tl_closed c3629tr_closed
noncomputable def c3629 : VerifiedNonhalting4 := ⟨c3629M,
  GhostNGram.check_neverHalts c3629M c3629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3629t_closed)⟩
noncomputable def c3630M : Machine 4 := unpackMachine4 15963855217
noncomputable def c3630tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c400f10c3c7cff0000c3c030f0fc03f31
noncomputable def c3630tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc80c3200cc8f00d0cfc43ff13ffc4ff0d
noncomputable def c3630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c3630tll c3630tlr
noncomputable def c3630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fc0f3f0c3fc0c3f0cf0c3fc300cfc30c30ff383f030cf380f0e0333803ce03f383cc3
noncomputable def c3630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3630tl c3630tr
noncomputable def c3630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3630t⟩
theorem c3630tll_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tll.values = true := by
  decide +kernel
theorem c3630tlr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tlr.values = true := by
  decide +kernel
theorem c3630tl_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c3630tll c3630tlr (by decide +kernel) c3630tll_closed c3630tlr_closed
theorem c3630tr_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630tr.values = true := by
  decide +kernel
theorem c3630t_closed : every (GhostNGram.checkLocal c3630M c3630S 2) c3630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3630tl c3630tr (by decide +kernel) c3630tl_closed c3630tr_closed
noncomputable def c3630 : VerifiedNonhalting4 := ⟨c3630M,
  GhostNGram.check_neverHalts c3630M c3630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3630t_closed)⟩
noncomputable def c3631M : Machine 4 := unpackMachine4 16155855217
noncomputable def c3631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc30ff0cf3803f203c383fce3c034f3f13ffc400f1000c3c0303c3c40c32
noncomputable def c3631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3631t⟩
theorem c3631t_closed : every (GhostNGram.checkLocal c3631M c3631S 2) c3631t.values = true := by
  decide +kernel
noncomputable def c3631 : VerifiedNonhalting4 := ⟨c3631M,
  GhostNGram.check_neverHalts c3631M c3631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3631t_closed)⟩
noncomputable def c3632M : Machine 4 := unpackMachine4 16219855217
noncomputable def c3632tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a8e3820000db38e0807580036a19c56000da8400000653820000000ca04075800040d00000000600eb400001808ad00000602715800040d
noncomputable def c3632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x798db67469c6636d9d1a719d1d474601e76751d1a719d9d47463ce201b6cba338806db2e00016751c780000db671e000e01b6cb8079d1d4746
noncomputable def c3632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85804830) c3632tll c3632tlr
noncomputable def c3632trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79806d8da9c6601b636a719ba8e8d201e6db3a34a719b6ce8d23ce2db3a93a338b6cea4e3ce2ea3a93a338ba8ea4e000edb3a938079ba8e8d2
noncomputable def c3632trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf388db69bb8ce236da6ecf38d9d49bb8ce367526ec0038db69bb3ce347526ee338d1d49bb3ce2000d6de33880035b7000f47526ec003d9d49bb
noncomputable def c3632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537815) c3632trl c3632trr
noncomputable def c3632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000925774) c3632tl c3632tr
noncomputable def c3632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1b6d67528ea36ce751c01b40018000), (unpackWindows 8 3 5 0x9c6603ce3389e719c5603ac0038000), c3632t⟩
theorem c3632tll_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tll.values = true := by
  decide +kernel
theorem c3632tlr_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tlr.values = true := by
  decide +kernel
theorem c3632tl_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85804830) c3632tll c3632tlr (by decide +kernel) c3632tll_closed c3632tlr_closed
theorem c3632trl_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632trl.values = true := by
  decide +kernel
theorem c3632trr_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632trr.values = true := by
  decide +kernel
theorem c3632tr_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537815) c3632trl c3632trr (by decide +kernel) c3632trl_closed c3632trr_closed
theorem c3632t_closed : every (GhostNGram.checkLocal c3632M c3632S 2) c3632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000925774) c3632tl c3632tr (by decide +kernel) c3632tl_closed c3632tr_closed
noncomputable def c3632 : VerifiedNonhalting4 := ⟨c3632M,
  GhostNGram.check_neverHalts c3632M c3632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3632t_closed)⟩
noncomputable def c3633M : Machine 4 := unpackMachine4 16283855217
noncomputable def c3633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xda38e080004a5271e8c56000da84000006538200012938e08075800040d8c5600010362b4000018000000000600eb400001800000000ca0407580036a1
noncomputable def c3633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c63494a51a318d2529468c63294a518003d25294601e3494a518003ca5294601e3294a518f18806da2e000036d1c78003806da2e8c6201b68b8f18ca52946
noncomputable def c3633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86320926) c3633tll c3633tlr
noncomputable def c3633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf494a2ec0038db48bb3c62000d6de31880035b7000f294a2ecf188db49468c6236d251a318b69294601e2da4a518f18b69294601e236d25180038003597
noncomputable def c3633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e201b634e318806d8d38c62da4a32cf188db48cb8c6236d232e318d2528cb01e2da4a32c078d2528cb3c63294a32e318ca528cb3c63494a32cf18b6928cb
noncomputable def c3633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32424405195) c3633trl c3633trr
noncomputable def c3633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996747590) c3633tl c3633tr
noncomputable def c3633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x36d1b49525294a401b40018000), (unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), c3633t⟩
theorem c3633tll_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tll.values = true := by
  decide +kernel
theorem c3633tlr_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tlr.values = true := by
  decide +kernel
theorem c3633tl_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86320926) c3633tll c3633tlr (by decide +kernel) c3633tll_closed c3633tlr_closed
theorem c3633trl_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633trl.values = true := by
  decide +kernel
theorem c3633trr_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633trr.values = true := by
  decide +kernel
theorem c3633tr_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32424405195) c3633trl c3633trr (by decide +kernel) c3633trl_closed c3633trr_closed
theorem c3633t_closed : every (GhostNGram.checkLocal c3633M c3633S 2) c3633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996747590) c3633tl c3633tr (by decide +kernel) c3633tl_closed c3633tr_closed
noncomputable def c3633 : VerifiedNonhalting4 := ⟨c3633M,
  GhostNGram.check_neverHalts c3633M c3633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3633t_closed)⟩
noncomputable def c3634M : Machine 4 := unpackMachine4 16539855217
noncomputable def c3634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3200fc80c323c034ff0d00cc800f13c3c7c3f0000c3c030f3fc0fff1
noncomputable def c3634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff0f3cc33f30ffcc3fce0fccc33ce0333803ce03f3830f3
noncomputable def c3634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c3634tl c3634tr
noncomputable def c3634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3634t⟩
theorem c3634tl_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tl.values = true := by
  decide +kernel
theorem c3634tr_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634tr.values = true := by
  decide +kernel
theorem c3634t_closed : every (GhostNGram.checkLocal c3634M c3634S 2) c3634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c3634tl c3634tr (by decide +kernel) c3634tl_closed c3634tr_closed
noncomputable def c3634 : VerifiedNonhalting4 := ⟨c3634M,
  GhostNGram.check_neverHalts c3634M c3634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3634t_closed)⟩
noncomputable def c3635M : Machine 4 := unpackMachine4 15775055217
noncomputable def c3635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc43ff1003c4f0f13f3c7cf30f0fc00c30000c3c030f30c3cff0
noncomputable def c3635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fc3fce03c0c0f3f00fc833ce3c034fc0d3fc340fce
noncomputable def c3635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c3635tl c3635tr
noncomputable def c3635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3635t⟩
theorem c3635tl_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tl.values = true := by
  decide +kernel
theorem c3635tr_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635tr.values = true := by
  decide +kernel
theorem c3635t_closed : every (GhostNGram.checkLocal c3635M c3635S 2) c3635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c3635tl c3635tr (by decide +kernel) c3635tl_closed c3635tr_closed
noncomputable def c3635 : VerifiedNonhalting4 := ⟨c3635M,
  GhostNGram.check_neverHalts c3635M c3635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3635t_closed)⟩
noncomputable def c3636M : Machine 4 := unpackMachine4 15839055217
noncomputable def c3636tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc31f3fc0f031030c7cf30000c3c030f30c3c3f0
noncomputable def c3636tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc433f10ffc43cf1003c430f13c3c4fcf1
noncomputable def c3636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c3636tll c3636tlr
noncomputable def c3636trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf383cce00f3803f23f034ff0d003c830ce
noncomputable def c3636trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc0f3f0c3fc3c3f0ff380f030c0fc033f
noncomputable def c3636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c3636trl c3636trr
noncomputable def c3636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3636tl c3636tr
noncomputable def c3636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3636t⟩
theorem c3636tll_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tll.values = true := by
  decide +kernel
theorem c3636tlr_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tlr.values = true := by
  decide +kernel
theorem c3636tl_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c3636tll c3636tlr (by decide +kernel) c3636tll_closed c3636tlr_closed
theorem c3636trl_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636trl.values = true := by
  decide +kernel
theorem c3636trr_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636trr.values = true := by
  decide +kernel
theorem c3636tr_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c3636trl c3636trr (by decide +kernel) c3636trl_closed c3636trr_closed
theorem c3636t_closed : every (GhostNGram.checkLocal c3636M c3636S 2) c3636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3636tl c3636tr (by decide +kernel) c3636tl_closed c3636tr_closed
noncomputable def c3636 : VerifiedNonhalting4 := ⟨c3636M,
  GhostNGram.check_neverHalts c3636M c3636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3636t_closed)⟩
noncomputable def c3637M : Machine 4 := unpackMachine4 15903055217
noncomputable def c3637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0d3c034fc0d0ffc4fcf10cfc4fff1003c7c3f0f3fc3cc30000c3c030f3cc0f0f1
noncomputable def c3637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff03cfc30ff03c0c30030f00c3f030ff3833ce03f38000e030c803f2030380003
noncomputable def c3637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c3637tl c3637tr
noncomputable def c3637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3637t⟩
theorem c3637tl_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637tl.values = true := by
  decide +kernel
theorem c3637tr_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637tr.values = true := by
  decide +kernel
theorem c3637t_closed : every (GhostNGram.checkLocal c3637M c3637S 2) c3637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c3637tl c3637tr (by decide +kernel) c3637tl_closed c3637tr_closed
noncomputable def c3637 : VerifiedNonhalting4 := ⟨c3637M,
  GhostNGram.check_neverHalts c3637M c3637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3637t_closed)⟩
noncomputable def c3638M : Machine 4 := unpackMachine4 15967055217
noncomputable def c3638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc4fff13c3c4fcf10cfc7c3f0f3fc3cc30000c3c030f3cc000f1
noncomputable def c3638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff0300c0f0303cfc0fce0ff3803f23f034ff0d0cf380003
noncomputable def c3638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3638tl c3638tr
noncomputable def c3638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3638t⟩
theorem c3638tl_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tl.values = true := by
  decide +kernel
theorem c3638tr_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638tr.values = true := by
  decide +kernel
theorem c3638t_closed : every (GhostNGram.checkLocal c3638M c3638S 2) c3638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3638tl c3638tr (by decide +kernel) c3638tl_closed c3638tr_closed
noncomputable def c3638 : VerifiedNonhalting4 := ⟨c3638M,
  GhostNGram.check_neverHalts c3638M c3638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3638t_closed)⟩
noncomputable def c3639M : Machine 4 := unpackMachine4 16159055217
noncomputable def c3639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0c3fc0fce00fc833ce03ccc33f10ffc400f1000c3c0303c3c4f00d
noncomputable def c3639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3639t⟩
theorem c3639t_closed : every (GhostNGram.checkLocal c3639M c3639S 2) c3639t.values = true := by
  decide +kernel
noncomputable def c3639 : VerifiedNonhalting4 := ⟨c3639M,
  GhostNGram.check_neverHalts c3639M c3639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3639t_closed)⟩
noncomputable def c3640M : Machine 4 := unpackMachine4 16479055217
noncomputable def c3640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc40cf10cfc43ff1f3fc000f1000c3c030f0fc0f0f1
noncomputable def c3640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff03ccc0f3f0c3fc0fce3fc3403f20cf383fce
noncomputable def c3640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3640tl c3640tr
noncomputable def c3640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3640t⟩
theorem c3640tl_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tl.values = true := by
  decide +kernel
theorem c3640tr_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640tr.values = true := by
  decide +kernel
theorem c3640t_closed : every (GhostNGram.checkLocal c3640M c3640S 2) c3640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3640tl c3640tr (by decide +kernel) c3640tl_closed c3640tr_closed
noncomputable def c3640 : VerifiedNonhalting4 := ⟨c3640M,
  GhostNGram.check_neverHalts c3640M c3640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3640t_closed)⟩
noncomputable def c3641M : Machine 4 := unpackMachine4 16543055217
noncomputable def c3641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d3cfc43ff13ffc4f0f1000c3c030003c433f1
noncomputable def c3641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc0f3f0fcfc3fce00fc833ce03f380f33
noncomputable def c3641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3641tl c3641tr
noncomputable def c3641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3641t⟩
theorem c3641tl_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tl.values = true := by
  decide +kernel
theorem c3641tr_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641tr.values = true := by
  decide +kernel
theorem c3641t_closed : every (GhostNGram.checkLocal c3641M c3641S 2) c3641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3641tl c3641tr (by decide +kernel) c3641tl_closed c3641tr_closed
noncomputable def c3641 : VerifiedNonhalting4 := ⟨c3641M,
  GhostNGram.check_neverHalts c3641M c3641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3641t_closed)⟩
noncomputable def c3642M : Machine 4 := unpackMachine4 16607055217
noncomputable def c3642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d3fc3433f10ffc4fff1f3fc000f1000c3c030f0fc0f0f1
noncomputable def c3642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc0ff303cfc30ff03ccc0cf30cf380fce0ff3803f3
noncomputable def c3642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3642tl c3642tr
noncomputable def c3642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3642t⟩
theorem c3642tl_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642tl.values = true := by
  decide +kernel
theorem c3642tr_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642tr.values = true := by
  decide +kernel
theorem c3642t_closed : every (GhostNGram.checkLocal c3642M c3642S 2) c3642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3642tl c3642tr (by decide +kernel) c3642tl_closed c3642tr_closed
noncomputable def c3642 : VerifiedNonhalting4 := ⟨c3642M,
  GhostNGram.check_neverHalts c3642M c3642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3642t_closed)⟩
noncomputable def c3643M : Machine 4 := unpackMachine4 15397455397
noncomputable def c3643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffffe0ff8ffe0cffc0d33c7cf1f330030c0c0ccc03c43f2
noncomputable def c3643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3643t⟩
theorem c3643t_closed : every (GhostNGram.checkLocal c3643M c3643S 1) c3643t.values = true := by
  decide +kernel
noncomputable def c3643 : VerifiedNonhalting4 := ⟨c3643M,
  GhostNGram.check_neverHalts c3643M c3643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3643t_closed)⟩
noncomputable def c3644M : Machine 4 := unpackMachine4 15467855217
noncomputable def c3644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef00c3fe33fbcfe3ff83f2f037c3233c4030c0c00f1f3c7c3e
noncomputable def c3644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3644t⟩
theorem c3644t_closed : every (GhostNGram.checkLocal c3644M c3644S 1) c3644t.values = true := by
  decide +kernel
noncomputable def c3644 : VerifiedNonhalting4 := ⟨c3644M,
  GhostNGram.check_neverHalts c3644M c3644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3644t_closed)⟩
noncomputable def c3645M : Machine 4 := unpackMachine4 15531855217
noncomputable def c3645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcf1f037c32f0c40f100c3030c0c4cf1
noncomputable def c3645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffffef00fc3ff3f83fe0fcbc3e33f8ffe
noncomputable def c3645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3645tl c3645tr
noncomputable def c3645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3645t⟩
theorem c3645tl_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tl.values = true := by
  decide +kernel
theorem c3645tr_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645tr.values = true := by
  decide +kernel
theorem c3645t_closed : every (GhostNGram.checkLocal c3645M c3645S 1) c3645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3645tl c3645tr (by decide +kernel) c3645tl_closed c3645tr_closed
noncomputable def c3645 : VerifiedNonhalting4 := ⟨c3645M,
  GhostNGram.check_neverHalts c3645M c3645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3645t_closed)⟩
noncomputable def c3646M : Machine 4 := unpackMachine4 15595855217
noncomputable def c3646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c0cbc320fc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe300fc030ffb3fef0f8cfef3f8ffe
noncomputable def c3646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3646tl c3646tr
noncomputable def c3646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3646t⟩
theorem c3646tl_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646tl.values = true := by
  decide +kernel
theorem c3646tr_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646tr.values = true := by
  decide +kernel
theorem c3646t_closed : every (GhostNGram.checkLocal c3646M c3646S 1) c3646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3646tl c3646tr (by decide +kernel) c3646tl_closed c3646tr_closed
noncomputable def c3646 : VerifiedNonhalting4 := ⟨c3646M,
  GhostNGram.check_neverHalts c3646M c3646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3646t_closed)⟩
noncomputable def c3647M : Machine 4 := unpackMachine4 15659855217
noncomputable def c3647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f0c83f2cfc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc003c00fc03cff8ffe33fbcfe0ffbffe
noncomputable def c3647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3647tl c3647tr
noncomputable def c3647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3647t⟩
theorem c3647tl_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tl.values = true := by
  decide +kernel
theorem c3647tr_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647tr.values = true := by
  decide +kernel
theorem c3647t_closed : every (GhostNGram.checkLocal c3647M c3647S 1) c3647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3647tl c3647tr (by decide +kernel) c3647tl_closed c3647tr_closed
noncomputable def c3647 : VerifiedNonhalting4 := ⟨c3647M,
  GhostNGram.check_neverHalts c3647M c3647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3647t_closed)⟩
noncomputable def c3648M : Machine 4 := unpackMachine4 15851855217
noncomputable def c3648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c0df034cf100c303003c7cf1
noncomputable def c3648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3648tl c3648tr
noncomputable def c3648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3648t⟩
theorem c3648tl_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648tl.values = true := by
  decide +kernel
theorem c3648tr_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648tr.values = true := by
  decide +kernel
theorem c3648t_closed : every (GhostNGram.checkLocal c3648M c3648S 1) c3648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3648tl c3648tr (by decide +kernel) c3648tl_closed c3648tr_closed
noncomputable def c3648 : VerifiedNonhalting4 := ⟨c3648M,
  GhostNGram.check_neverHalts c3648M c3648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3648t_closed)⟩
noncomputable def c3649M : Machine 4 := unpackMachine4 15915855217
noncomputable def c3649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc0df0c8cf100c303003c7cf1
noncomputable def c3649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef00c3fef0f8cfef3f8ffe
noncomputable def c3649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3649tl c3649tr
noncomputable def c3649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3649t⟩
theorem c3649tl_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tl.values = true := by
  decide +kernel
theorem c3649tr_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649tr.values = true := by
  decide +kernel
theorem c3649t_closed : every (GhostNGram.checkLocal c3649M c3649S 1) c3649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3649tl c3649tr (by decide +kernel) c3649tl_closed c3649tr_closed
noncomputable def c3649 : VerifiedNonhalting4 := ⟨c3649M,
  GhostNGram.check_neverHalts c3649M c3649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3649t_closed)⟩
noncomputable def c3650M : Machine 4 := unpackMachine4 15979855217
noncomputable def c3650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c7c0df0c80f100c3030f0c4cf1
noncomputable def c3650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff00cc3ff0fcffe33fbcfe0ffbffe
noncomputable def c3650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3650tl c3650tr
noncomputable def c3650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3650t⟩
theorem c3650tl_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tl.values = true := by
  decide +kernel
theorem c3650tr_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650tr.values = true := by
  decide +kernel
theorem c3650t_closed : every (GhostNGram.checkLocal c3650M c3650S 1) c3650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3650tl c3650tr (by decide +kernel) c3650tl_closed c3650tr_closed
noncomputable def c3650 : VerifiedNonhalting4 := ⟨c3650M,
  GhostNGram.check_neverHalts c3650M c3650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3650t_closed)⟩
noncomputable def c3651M : Machine 4 := unpackMachine4 16171855217
noncomputable def c3651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcf1f0340f100c3030f0c4cf1
noncomputable def c3651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffef0cc3fef0f8cfef3f8ffe
noncomputable def c3651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3651tl c3651tr
noncomputable def c3651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3651t⟩
theorem c3651tl_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tl.values = true := by
  decide +kernel
theorem c3651tr_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651tr.values = true := by
  decide +kernel
theorem c3651t_closed : every (GhostNGram.checkLocal c3651M c3651S 1) c3651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3651tl c3651tr (by decide +kernel) c3651tl_closed c3651tr_closed
noncomputable def c3651 : VerifiedNonhalting4 := ⟨c3651M,
  GhostNGram.check_neverHalts c3651M c3651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3651t_closed)⟩
noncomputable def c3652M : Machine 4 := unpackMachine4 16235855217
noncomputable def c3652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef0cc3fe33fbcfe3ff83f2f037c3233c4030c0c00f1f3c7c3e
noncomputable def c3652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3652t⟩
theorem c3652t_closed : every (GhostNGram.checkLocal c3652M c3652S 1) c3652t.values = true := by
  decide +kernel
noncomputable def c3652 : VerifiedNonhalting4 := ⟨c3652M,
  GhostNGram.check_neverHalts c3652M c3652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3652t_closed)⟩
noncomputable def c3653M : Machine 4 := unpackMachine4 16299855217
noncomputable def c3653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef0cc3fe33fbcfe3ff83f2f037c3233c4030c0c00f1f3c7c3e
noncomputable def c3653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3653t⟩
theorem c3653t_closed : every (GhostNGram.checkLocal c3653M c3653S 1) c3653t.values = true := by
  decide +kernel
noncomputable def c3653 : VerifiedNonhalting4 := ⟨c3653M,
  GhostNGram.check_neverHalts c3653M c3653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3653t_closed)⟩
noncomputable def c3654M : Machine 4 := unpackMachine4 16555855217
noncomputable def c3654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffef0cc3fe33fbcfe3ff83f2f037c3233c4030c0c00f1f3c7c3e
noncomputable def c3654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3654t⟩
theorem c3654t_closed : every (GhostNGram.checkLocal c3654M c3654S 1) c3654t.values = true := by
  decide +kernel
noncomputable def c3654 : VerifiedNonhalting4 := ⟨c3654M,
  GhostNGram.check_neverHalts c3654M c3654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3654t_closed)⟩
noncomputable def c3655M : Machine 4 := unpackMachine4 16619855217
noncomputable def c3655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc0df0c8cf100c303003c7cf1
noncomputable def c3655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffe33fbcfe0ffbffe
noncomputable def c3655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3655tl c3655tr
noncomputable def c3655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3655t⟩
theorem c3655tl_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tl.values = true := by
  decide +kernel
theorem c3655tr_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655tr.values = true := by
  decide +kernel
theorem c3655t_closed : every (GhostNGram.checkLocal c3655M c3655S 1) c3655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3655tl c3655tr (by decide +kernel) c3655tl_closed c3655tr_closed
noncomputable def c3655 : VerifiedNonhalting4 := ⟨c3655M,
  GhostNGram.check_neverHalts c3655M c3655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3655t_closed)⟩
noncomputable def c3656M : Machine 4 := unpackMachine4 15407055217
noncomputable def c3656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbcf1f0340f100c303033c43f2
noncomputable def c3656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3656t⟩
theorem c3656t_closed : every (GhostNGram.checkLocal c3656M c3656S 1) c3656t.values = true := by
  decide +kernel
noncomputable def c3656 : VerifiedNonhalting4 := ⟨c3656M,
  GhostNGram.check_neverHalts c3656M c3656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3656t_closed)⟩
noncomputable def c3657M : Machine 4 := unpackMachine4 15413455277
noncomputable def c3657tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1de000103407780038a10000000ca04ef40071a5c3bd0d5c697000046eb2813bd001b57400000e375c80000b8dd7200000e3991c00000000600ef400001800000b8e6470ef4356d5d0
noncomputable def c3657tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe000de5c003c6eb797002401c6f99e8a0dab6c67a28b6adb180093571be6000ed5c72f80005d65382000e01c72f8077ae3742d01deb6ae2840778e3742d00000194e09e8a00036c6
noncomputable def c3657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32092371105) c3657tl c3657tr
noncomputable def c3657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb8dc71bb57100e2d5b4036c6eb5b5636ac0018000), (unpackWindows 4 3 5 0x1de77a00038000), c3657t⟩
theorem c3657tl_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tl.values = true := by
  decide +kernel
theorem c3657tr_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657tr.values = true := by
  decide +kernel
theorem c3657t_closed : every (GhostNGram.checkLocal c3657M c3657S 2) c3657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32092371105) c3657tl c3657tr (by decide +kernel) c3657tl_closed c3657tr_closed
noncomputable def c3657 : VerifiedNonhalting4 := ⟨c3657M,
  GhostNGram.check_neverHalts c3657M c3657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3657t_closed)⟩
noncomputable def c3658M : Machine 4 := unpackMachine4 15413455477
noncomputable def c3658t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3c03403f20cff800f1000c3c03003ff0f0f1
noncomputable def c3658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3658t⟩
theorem c3658t_closed : every (GhostNGram.checkLocal c3658M c3658S 2) c3658t.values = true := by
  decide +kernel
noncomputable def c3658 : VerifiedNonhalting4 := ⟨c3658M,
  GhostNGram.check_neverHalts c3658M c3658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3658t_closed)⟩
noncomputable def c3659M : Machine 4 := unpackMachine4 15416655497
noncomputable def c3659t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc0fcd00fc833fe003c4f0f1000c3c03000ff0f00d
noncomputable def c3659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3659t⟩
theorem c3659t_closed : every (GhostNGram.checkLocal c3659M c3659S 2) c3659t.values = true := by
  decide +kernel
noncomputable def c3659 : VerifiedNonhalting4 := ⟨c3659M,
  GhostNGram.check_neverHalts c3659M c3659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3659t_closed)⟩
noncomputable def c3660M : Machine 4 := unpackMachine4 15419855297
noncomputable def c3660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x57f9382edfa01d75f40000065382d37a000eb074de800081501e6000ea8407e8075d7d0000000ca06fdd0003754d3960000a05bd8000018000000000600f3400001803f74000dd50079800040d
noncomputable def c3660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ba68005eff3f6e3affb9efdb8ebfee7000e000e65fba68075ff6ee9c000163c0038ebfee701fb5fe6faafdd00bf6ba000e01d7f3afdd0ebfcb6ee9c0017eb8fdd0ebfcb63f7402fdaebb7ed7f9bea
noncomputable def c3660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15465630) c3660tl c3660tr
noncomputable def c3660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xebf00ea00140018000), (unpackWindows 12 3 5 0xedfba6f407edfba3f757edcfdb80f3ee9ddd340038000), c3660t⟩
theorem c3660tl_closed : every (GhostNGram.checkLocal c3660M c3660S 2) c3660tl.values = true := by
  decide +kernel
theorem c3660tr_closed : every (GhostNGram.checkLocal c3660M c3660S 2) c3660tr.values = true := by
  decide +kernel
theorem c3660t_closed : every (GhostNGram.checkLocal c3660M c3660S 2) c3660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15465630) c3660tl c3660tr (by decide +kernel) c3660tl_closed c3660tr_closed
noncomputable def c3660 : VerifiedNonhalting4 := ⟨c3660M,
  GhostNGram.check_neverHalts c3660M c3660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3660t_closed)⟩
noncomputable def c3661M : Machine 4 := unpackMachine4 15419855477
noncomputable def c3661tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1f55f0034da757d57c000068b5f55f0000d369007440000203557da8578595c000000003140401d10000d32155f6834e1657157da0000cf4c1df6834e1657157da000003000000000000c007448000003001df6800033d3077da8578595c
noncomputable def c3661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1f55f0d3857560001c00d3851801df0d3857561df68000b34f800000d38571e0000215e15c7957da0002cd3e0000178571c080000003147020000138571c0801df4e15da857d57d785769d401df0034da850077d78576a15f68f00000b0e
noncomputable def c3661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 551264657463925) c3661tll c3661tlr
noncomputable def c3661trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x77d54e15e17e55f5400d385f800074e15e17e7d57d774d55a9f55f4dd3556a0077d774d55a877d50034e17e7d57c02cd55a957da85774d660077c02cd55a957da0d374d667d57e15e15d5877da0d374d661df6a15dd359801df4dd3556a
noncomputable def c3661trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x785785f5f55f5615dd7cdc00070d385f5f55f5434dd7cdd57d50002df371df5434dd7cdc77d585775f370001c0003445df6994e15dd867da657857761957d55e15e17e0001d785785f877d55e15e17e7da6400d3761877d50002df37
noncomputable def c3661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378048626418046) c3661trl c3661trr
noncomputable def c3661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2059528591190) c3661tl c3661tr
noncomputable def c3661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x8578434e18577434dd5e15d38570034c000b0000c0000), (unpackWindows 9 3 6 0x1f55f0077d57da1df6957d51df5401d10001c0000), c3661t⟩
theorem c3661tll_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661tll.values = true := by
  decide +kernel
theorem c3661tlr_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661tlr.values = true := by
  decide +kernel
theorem c3661tl_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 551264657463925) c3661tll c3661tlr (by decide +kernel) c3661tll_closed c3661tlr_closed
theorem c3661trl_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661trl.values = true := by
  decide +kernel
theorem c3661trr_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661trr.values = true := by
  decide +kernel
theorem c3661tr_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378048626418046) c3661trl c3661trr (by decide +kernel) c3661trl_closed c3661trr_closed
theorem c3661t_closed : every (GhostNGram.checkLocal c3661M c3661S 2) c3661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2059528591190) c3661tl c3661tr (by decide +kernel) c3661tl_closed c3661tr_closed
noncomputable def c3661 : VerifiedNonhalting4 := ⟨c3661M,
  GhostNGram.check_neverHalts c3661M c3661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3661t_closed)⟩
noncomputable def c3662M : Machine 4 := unpackMachine4 15423055237
noncomputable def c3662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf34f0f13c03433cd3033000f1000c3c030c003300f1
noncomputable def c3662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfffcc3fc0fffc3fff33fec0fc8c3f20cff830ff
noncomputable def c3662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3662tl c3662tr
noncomputable def c3662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3662t⟩
theorem c3662tl_closed : every (GhostNGram.checkLocal c3662M c3662S 2) c3662tl.values = true := by
  decide +kernel
theorem c3662tr_closed : every (GhostNGram.checkLocal c3662M c3662S 2) c3662tr.values = true := by
  decide +kernel
theorem c3662t_closed : every (GhostNGram.checkLocal c3662M c3662S 2) c3662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3662tl c3662tr (by decide +kernel) c3662tl_closed c3662tr_closed
noncomputable def c3662 : VerifiedNonhalting4 := ⟨c3662M,
  GhostNGram.check_neverHalts c3662M c3662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3662t_closed)⟩
noncomputable def c3663M : Machine 4 := unpackMachine4 15423055257
noncomputable def c3663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf37000d3c03433cd003c700f1000c3c03030330f0f1
noncomputable def c3663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfffcc3fc0fffc3fff33fec0fc8c3f20cff830ff
noncomputable def c3663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3663tl c3663tr
noncomputable def c3663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3663t⟩
theorem c3663tl_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663tl.values = true := by
  decide +kernel
theorem c3663tr_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663tr.values = true := by
  decide +kernel
theorem c3663t_closed : every (GhostNGram.checkLocal c3663M c3663S 2) c3663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3663tl c3663tr (by decide +kernel) c3663tl_closed c3663tr_closed
noncomputable def c3663 : VerifiedNonhalting4 := ⟨c3663M,
  GhostNGram.check_neverHalts c3663M c3663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3663t_closed)⟩
noncomputable def c3664M : Machine 4 := unpackMachine4 15423055337
noncomputable def c3664tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f00ccc3cf300fcc3cc30000c3c030030c3c330
noncomputable def c3664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f30cccc30f300f0cf0fc3cff000c30c0cc
noncomputable def c3664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c3664tll c3664tlr
noncomputable def c3664trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc34fc0d3cc34fff13c3c4fcf13cfc4f00d
noncomputable def c3664trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc30ff0f3fc33fe0cf343fcd00fc83ffe
noncomputable def c3664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3664trl c3664trr
noncomputable def c3664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3664tl c3664tr
noncomputable def c3664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3664t⟩
theorem c3664tll_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664tll.values = true := by
  decide +kernel
theorem c3664tlr_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664tlr.values = true := by
  decide +kernel
theorem c3664tl_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c3664tll c3664tlr (by decide +kernel) c3664tll_closed c3664tlr_closed
theorem c3664trl_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664trl.values = true := by
  decide +kernel
theorem c3664trr_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664trr.values = true := by
  decide +kernel
theorem c3664tr_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3664trl c3664trr (by decide +kernel) c3664trl_closed c3664trr_closed
theorem c3664t_closed : every (GhostNGram.checkLocal c3664M c3664S 2) c3664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3664tl c3664tr (by decide +kernel) c3664tl_closed c3664tr_closed
noncomputable def c3664 : VerifiedNonhalting4 := ⟨c3664M,
  GhostNGram.check_neverHalts c3664M c3664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3664t_closed)⟩
noncomputable def c3665M : Machine 4 := unpackMachine4 15423055437
noncomputable def c3665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3c3c4f00d003c7303c303f300f1c00f0f030000f03030000c3c030cc0c0c03c
noncomputable def c3665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fff0c3fc33feccffb30ffc0fcb33cd00fcb30cd3033430cd0cf34c3f2
noncomputable def c3665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c3665tl c3665tr
noncomputable def c3665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3665t⟩
theorem c3665tl_closed : every (GhostNGram.checkLocal c3665M c3665S 2) c3665tl.values = true := by
  decide +kernel
theorem c3665tr_closed : every (GhostNGram.checkLocal c3665M c3665S 2) c3665tr.values = true := by
  decide +kernel
theorem c3665t_closed : every (GhostNGram.checkLocal c3665M c3665S 2) c3665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c3665tl c3665tr (by decide +kernel) c3665tl_closed c3665tr_closed
noncomputable def c3665 : VerifiedNonhalting4 := ⟨c3665M,
  GhostNGram.check_neverHalts c3665M c3665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3665t_closed)⟩
noncomputable def c3666M : Machine 4 := unpackMachine4 15423055537
noncomputable def c3666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c3c0303c3c0f3f0
noncomputable def c3666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff00ffc33ff0c3fc303f3c0fc00ff3c3fc
noncomputable def c3666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c3666tll c3666tlr
noncomputable def c3666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc33ff03ffc33fe00fc80ff20c3fc3fcd3cf340fcd3c334f0f103fc4f00d0cf34ffcd
noncomputable def c3666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3666tl c3666tr
noncomputable def c3666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3666t⟩
theorem c3666tll_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666tll.values = true := by
  decide +kernel
theorem c3666tlr_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666tlr.values = true := by
  decide +kernel
theorem c3666tl_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c3666tll c3666tlr (by decide +kernel) c3666tll_closed c3666tlr_closed
theorem c3666tr_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666tr.values = true := by
  decide +kernel
theorem c3666t_closed : every (GhostNGram.checkLocal c3666M c3666S 2) c3666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3666tl c3666tr (by decide +kernel) c3666tl_closed c3666tr_closed
noncomputable def c3666 : VerifiedNonhalting4 := ⟨c3666M,
  GhostNGram.check_neverHalts c3666M c3666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3666t_closed)⟩
noncomputable def c3667M : Machine 4 := unpackMachine4 15423055577
noncomputable def c3667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd00fc833cd3c037f00d3cf3400f13c3c4c0fc000c3c030f03f3f0f1
noncomputable def c3667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffc3fc0fff0fffff3fe0c3fc33fe3cfcbf3f23cff8f0ff
noncomputable def c3667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c3667tl c3667tr
noncomputable def c3667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3667t⟩
theorem c3667tl_closed : every (GhostNGram.checkLocal c3667M c3667S 2) c3667tl.values = true := by
  decide +kernel
theorem c3667tr_closed : every (GhostNGram.checkLocal c3667M c3667S 2) c3667tr.values = true := by
  decide +kernel
theorem c3667t_closed : every (GhostNGram.checkLocal c3667M c3667S 2) c3667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c3667tl c3667tr (by decide +kernel) c3667tl_closed c3667tr_closed
noncomputable def c3667 : VerifiedNonhalting4 := ⟨c3667M,
  GhostNGram.check_neverHalts c3667M c3667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3667t_closed)⟩
noncomputable def c3668M : Machine 4 := unpackMachine4 15435863217
noncomputable def c3668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f233cbc0d00cbcf233c40f1c3c703100c3030f0c7cf1
noncomputable def c3668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cfceff3bc3f0f38ccef3380ce003b00ec33b3ce
noncomputable def c3668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3668tl c3668tr
noncomputable def c3668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3668t⟩
theorem c3668tl_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tl.values = true := by
  decide +kernel
theorem c3668tr_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668tr.values = true := by
  decide +kernel
theorem c3668t_closed : every (GhostNGram.checkLocal c3668M c3668S 1) c3668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3668tl c3668tr (by decide +kernel) c3668tl_closed c3668tr_closed
noncomputable def c3668 : VerifiedNonhalting4 := ⟨c3668M,
  GhostNGram.check_neverHalts c3668M c3668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3668t_closed)⟩
noncomputable def c3669M : Machine 4 := unpackMachine4 16075863217
noncomputable def c3669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f337c0d3334032c3c7c3103c403100c3c30c0c700d
noncomputable def c3669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff338c33f0ffff2c03b3f2f3c83f23fc8cce
noncomputable def c3669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3669tl c3669tr
noncomputable def c3669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3669t⟩
theorem c3669tl_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669tl.values = true := by
  decide +kernel
theorem c3669tr_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669tr.values = true := by
  decide +kernel
theorem c3669t_closed : every (GhostNGram.checkLocal c3669M c3669S 1) c3669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3669tl c3669tr (by decide +kernel) c3669tl_closed c3669tr_closed
noncomputable def c3669 : VerifiedNonhalting4 := ⟨c3669M,
  GhostNGram.check_neverHalts c3669M c3669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3669t_closed)⟩
noncomputable def c3670M : Machine 4 := unpackMachine4 15381463277
noncomputable def c3670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203c70f1f037f0cc0c730c00c030c3c33c31
noncomputable def c3670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcce30ffc3f3fcbff2f3c83f2cfc8cce
noncomputable def c3670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3670tl c3670tr
noncomputable def c3670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3670t⟩
theorem c3670tl_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670tl.values = true := by
  decide +kernel
theorem c3670tr_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670tr.values = true := by
  decide +kernel
theorem c3670t_closed : every (GhostNGram.checkLocal c3670M c3670S 1) c3670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3670tl c3670tr (by decide +kernel) c3670tl_closed c3670tr_closed
noncomputable def c3670 : VerifiedNonhalting4 := ⟨c3670M,
  GhostNGram.check_neverHalts c3670M c3670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3670t_closed)⟩
noncomputable def c3671M : Machine 4 := unpackMachine4 15381463477
noncomputable def c3671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff33bc3f0fc8cf2f3c8cce03c7031f0c4f3c00c033cfcf3c0d
noncomputable def c3671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3671t⟩
theorem c3671t_closed : every (GhostNGram.checkLocal c3671M c3671S 1) c3671t.values = true := by
  decide +kernel
noncomputable def c3671 : VerifiedNonhalting4 := ⟨c3671M,
  GhostNGram.check_neverHalts c3671M c3671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3671t_closed)⟩
noncomputable def c3672M : Machine 4 := unpackMachine4 15381463597
noncomputable def c3672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f23cc37f30dfc037c0f13c034330d003c7c031fc0c4f33c000c0333cfccf0c0f1
noncomputable def c3672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffc0fcf0cefc338f3f200fc833f2fcfc830ff
noncomputable def c3672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3672tl c3672tr
noncomputable def c3672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3672t⟩
theorem c3672tl_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tl.values = true := by
  decide +kernel
theorem c3672tr_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672tr.values = true := by
  decide +kernel
theorem c3672t_closed : every (GhostNGram.checkLocal c3672M c3672S 2) c3672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3672tl c3672tr (by decide +kernel) c3672tl_closed c3672tr_closed
noncomputable def c3672 : VerifiedNonhalting4 := ⟨c3672M,
  GhostNGram.check_neverHalts c3672M c3672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3672t_closed)⟩
noncomputable def c3673M : Machine 4 := unpackMachine4 16091863217
noncomputable def c3673tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc40f1ccc7f31c3c7c3100c7031f3c0030f0c3f30ffc0331
noncomputable def c3673tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cbfcd00cb3cdf3343cd3f370cdfc340cd0c3400dc037c0dcc34ccd
noncomputable def c3673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3673tll c3673tlr
noncomputable def c3673trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3830ecc38c0e003b00ef038ff20fcb3f233cbc3203cb0f2f3cbff2
noncomputable def c3673trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33fff33f0ccf33ff38ccef338fce30ccc3f
noncomputable def c3673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3673trl c3673trr
noncomputable def c3673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3673tl c3673tr
noncomputable def c3673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3673t⟩
theorem c3673tll_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tll.values = true := by
  decide +kernel
theorem c3673tlr_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tlr.values = true := by
  decide +kernel
theorem c3673tl_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3673tll c3673tlr (by decide +kernel) c3673tll_closed c3673tlr_closed
theorem c3673trl_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673trl.values = true := by
  decide +kernel
theorem c3673trr_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673trr.values = true := by
  decide +kernel
theorem c3673tr_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3673trl c3673trr (by decide +kernel) c3673trl_closed c3673trr_closed
theorem c3673t_closed : every (GhostNGram.checkLocal c3673M c3673S 1) c3673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3673tl c3673tr (by decide +kernel) c3673tl_closed c3673tr_closed
noncomputable def c3673 : VerifiedNonhalting4 := ⟨c3673M,
  GhostNGram.check_neverHalts c3673M c3673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3673t_closed)⟩
noncomputable def c3674M : Machine 4 := unpackMachine4 15775063217
noncomputable def c3674tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b620016764076800050d01db3b21434ed54e76aa16bda0000a040000003281000000006000004ec81803b540000a040005903281
noncomputable def c3674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382002339ce764ed8ce739d901f339ce76407c96739d96bda59ce76400896739d93b6259ce765af6ce739d9
noncomputable def c3674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33420949977) c3674tll c3674tlr
noncomputable def c3674trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ce73b66000139ced18076ce73b46000e59ced98ed7ce73b3601da0015ea8076ced57aa3b5e0016cd807680b3b46
noncomputable def c3674trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed7ce766d7000f39db2dc07680b68bf01db39da2fc0004e7689f3b5e0001a5c0038003697000f640da5c0039676cb7
noncomputable def c3674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82273283) c3674trl c3674trr
noncomputable def c3674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33969026) c3674tl c3674tr
noncomputable def c3674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e769ce659cc059cec8000b640c0018000), (unpackWindows 4 3 5 0x3b5e03b40038000), c3674t⟩
theorem c3674tll_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tll.values = true := by
  decide +kernel
theorem c3674tlr_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tlr.values = true := by
  decide +kernel
theorem c3674tl_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33420949977) c3674tll c3674tlr (by decide +kernel) c3674tll_closed c3674tlr_closed
theorem c3674trl_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674trl.values = true := by
  decide +kernel
theorem c3674trr_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674trr.values = true := by
  decide +kernel
theorem c3674tr_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82273283) c3674trl c3674trr (by decide +kernel) c3674trl_closed c3674trr_closed
theorem c3674t_closed : every (GhostNGram.checkLocal c3674M c3674S 2) c3674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33969026) c3674tl c3674tr (by decide +kernel) c3674tl_closed c3674tr_closed
noncomputable def c3674 : VerifiedNonhalting4 := ⟨c3674M,
  GhostNGram.check_neverHalts c3674M c3674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3674t_closed)⟩
noncomputable def c3675M : Machine 4 := unpackMachine4 15467863217
noncomputable def c3675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcf1f037c32f0c40f100c3030c0c4cf1
noncomputable def c3675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffffef00fc3ff3f83fe0fcbc3e33f8ffe
noncomputable def c3675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3675tl c3675tr
noncomputable def c3675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3675t⟩
theorem c3675tl_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675tl.values = true := by
  decide +kernel
theorem c3675tr_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675tr.values = true := by
  decide +kernel
theorem c3675t_closed : every (GhostNGram.checkLocal c3675M c3675S 1) c3675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3675tl c3675tr (by decide +kernel) c3675tl_closed c3675tr_closed
noncomputable def c3675 : VerifiedNonhalting4 := ⟨c3675M,
  GhostNGram.check_neverHalts c3675M c3675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3675t_closed)⟩
noncomputable def c3676M : Machine 4 := unpackMachine4 16107863217
noncomputable def c3676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f337c0d3337c32c3c7c3103c403100c3c30c0c700d
noncomputable def c3676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff3fbc33f0ffff2f0fb3f2f3c83f23fc8cfe
noncomputable def c3676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3676tl c3676tr
noncomputable def c3676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3676t⟩
theorem c3676tl_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tl.values = true := by
  decide +kernel
theorem c3676tr_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676tr.values = true := by
  decide +kernel
theorem c3676t_closed : every (GhostNGram.checkLocal c3676M c3676S 1) c3676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3676tl c3676tr (by decide +kernel) c3676tl_closed c3676tr_closed
noncomputable def c3676 : VerifiedNonhalting4 := ⟨c3676M,
  GhostNGram.check_neverHalts c3676M c3676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3676t_closed)⟩
noncomputable def c3677M : Machine 4 := unpackMachine4 15423063217
noncomputable def c3677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8ccdf3370f2c0340f1c3c703100c0031f0c7c0d
noncomputable def c3677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffcfe30ffff2cfc8ff233fbc3f
noncomputable def c3677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3677tl c3677tr
noncomputable def c3677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3677t⟩
theorem c3677tl_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677tl.values = true := by
  decide +kernel
theorem c3677tr_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677tr.values = true := by
  decide +kernel
theorem c3677t_closed : every (GhostNGram.checkLocal c3677M c3677S 1) c3677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3677tl c3677tr (by decide +kernel) c3677tl_closed c3677tr_closed
noncomputable def c3677 : VerifiedNonhalting4 := ⟨c3677M,
  GhostNGram.check_neverHalts c3677M c3677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3677t_closed)⟩
noncomputable def c3678M : Machine 4 := unpackMachine4 15432671217
noncomputable def c3678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cb032033700df0370cd33c40f1c3c403100c3030f0c7cf1
noncomputable def c3678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccffff3b3ce3f38c03f33800e3338ff20fcb3f2ffc83ce
noncomputable def c3678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3678tl c3678tr
noncomputable def c3678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3678t⟩
theorem c3678tl_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678tl.values = true := by
  decide +kernel
theorem c3678tr_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678tr.values = true := by
  decide +kernel
theorem c3678t_closed : every (GhostNGram.checkLocal c3678M c3678S 1) c3678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3678tl c3678tr (by decide +kernel) c3678tl_closed c3678tr_closed
noncomputable def c3678 : VerifiedNonhalting4 := ⟨c3678M,
  GhostNGram.check_neverHalts c3678M c3678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3678t_closed)⟩
noncomputable def c3679M : Machine 4 := unpackMachine4 15435871217
noncomputable def c3679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc0d00cb032c3c4cf100c303003c7cf1
noncomputable def c3679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c3679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3679tl c3679tr
noncomputable def c3679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3679t⟩
theorem c3679tl_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tl.values = true := by
  decide +kernel
theorem c3679tr_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679tr.values = true := by
  decide +kernel
theorem c3679t_closed : every (GhostNGram.checkLocal c3679M c3679S 1) c3679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3679tl c3679tr (by decide +kernel) c3679tl_closed c3679tr_closed
noncomputable def c3679 : VerifiedNonhalting4 := ⟨c3679M,
  GhostNGram.check_neverHalts c3679M c3679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3679t_closed)⟩
noncomputable def c3680M : Machine 4 := unpackMachine4 15439071217
noncomputable def c3680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8c0df037032c3c4cf100c303003c7cf1
noncomputable def c3680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf38c03
noncomputable def c3680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3680tl c3680tr
noncomputable def c3680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3680t⟩
theorem c3680tl_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tl.values = true := by
  decide +kernel
theorem c3680tr_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680tr.values = true := by
  decide +kernel
theorem c3680t_closed : every (GhostNGram.checkLocal c3680M c3680S 1) c3680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3680tl c3680tr (by decide +kernel) c3680tl_closed c3680tr_closed
noncomputable def c3680 : VerifiedNonhalting4 := ⟨c3680M,
  GhostNGram.check_neverHalts c3680M c3680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3680t_closed)⟩
noncomputable def c3681M : Machine 4 := unpackMachine4 15445471217
noncomputable def c3681tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77d18c5457a8e000fa84003f691f3d01de000143400000032810000c644a04000519191d5675dbf6f40000518c8c8567401f6f400778fb48a800000000601474000018001df7ed22a0003f68c8f8
noncomputable def c3681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eacdfb4d33000ec645e5deac8fb4d337a8e000100c07f5fb46463bd5dbf699800380037970025da31918ef5007da1e3bd5da332c800000653827ab37edfba4ef500003820000c894e0807f0fb4646
noncomputable def c3681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107905900265) c3681tl c3681tr
noncomputable def c3681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1dbf403edfb71f6f7ed07da3191ed1946300018000), (unpackWindows 6 3 5 0x1eac80ef3bd4f51c0038000), c3681t⟩
theorem c3681tl_closed : every (GhostNGram.checkLocal c3681M c3681S 2) c3681tl.values = true := by
  decide +kernel
theorem c3681tr_closed : every (GhostNGram.checkLocal c3681M c3681S 2) c3681tr.values = true := by
  decide +kernel
theorem c3681t_closed : every (GhostNGram.checkLocal c3681M c3681S 2) c3681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107905900265) c3681tl c3681tr (by decide +kernel) c3681tl_closed c3681tr_closed
noncomputable def c3681 : VerifiedNonhalting4 := ⟨c3681M,
  GhostNGram.check_neverHalts c3681M c3681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3681t_closed)⟩
noncomputable def c3682M : Machine 4 := unpackMachine4 15448671217
noncomputable def c3682tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa00bea6d052802fa9b69b8800c9b901e23eda6a69b88000cb1a6e201f7364078800050d000169fa8769b880002810000000060147400001800000000ca062a38003ea1
noncomputable def c3682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c540000e0800000653820529dcfa9b694a773ea6da6e2000ddd414a033ea6da5280cfa9b694a327ea6d0028c9fa9b414a327ea6d00280cfa9b400a773ea6d
noncomputable def c3682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837363550829) c3682tll c3682tlr
noncomputable def c3682trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x294a0005dfa0528064f7ea94d8fb9f46a5360067d1814d8fb9f46052800177ea94d8193f46000fdb4fd1a94d8005f463c5401f6c7814d8005f460536064fd1814d8019f46
noncomputable def c3682trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa536000239e94d807d8e7000e000e25e94d800c8cf05363eda33e94a0fb9dfa8a8e000100e94a0019dfa0029db4f7e814a0019dfa05283ee77ea94d8000897
noncomputable def c3682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837364424186) c3682trl c3682trr
noncomputable def c3682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785745237518) c3682tl c3682tr
noncomputable def c3682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3e8fb900323edbb698193001800140018000), (unpackWindows 11 3 5 0x14a6c14dd294052800529b880f13c55151c0038000), c3682t⟩
theorem c3682tll_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682tll.values = true := by
  decide +kernel
theorem c3682tlr_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682tlr.values = true := by
  decide +kernel
theorem c3682tl_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837363550829) c3682tll c3682tlr (by decide +kernel) c3682tll_closed c3682tlr_closed
theorem c3682trl_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682trl.values = true := by
  decide +kernel
theorem c3682trr_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682trr.values = true := by
  decide +kernel
theorem c3682tr_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837364424186) c3682trl c3682trr (by decide +kernel) c3682trl_closed c3682trr_closed
theorem c3682t_closed : every (GhostNGram.checkLocal c3682M c3682S 2) c3682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785745237518) c3682tl c3682tr (by decide +kernel) c3682tl_closed c3682tr_closed
noncomputable def c3682 : VerifiedNonhalting4 := ⟨c3682M,
  GhostNGram.check_neverHalts c3682M c3682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3682t_closed)⟩
noncomputable def c3683M : Machine 4 := unpackMachine4 15455071217
noncomputable def c3683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c3c03f000c303003c33f0
noncomputable def c3683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0320fcb3f2f037ccdcfc4ff1ffc7fcd
noncomputable def c3683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3683tll c3683tlr
noncomputable def c3683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cc03f00c303cf38fcec03b0ce0f3bfce
noncomputable def c3683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3ffc0c33fccfff3f
noncomputable def c3683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c3683trl c3683trr
noncomputable def c3683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3683tl c3683tr
noncomputable def c3683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3683t⟩
theorem c3683tll_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tll.values = true := by
  decide +kernel
theorem c3683tlr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tlr.values = true := by
  decide +kernel
theorem c3683tl_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3683tll c3683tlr (by decide +kernel) c3683tll_closed c3683tlr_closed
theorem c3683trl_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683trl.values = true := by
  decide +kernel
theorem c3683trr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683trr.values = true := by
  decide +kernel
theorem c3683tr_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c3683trl c3683trr (by decide +kernel) c3683trl_closed c3683trr_closed
theorem c3683t_closed : every (GhostNGram.checkLocal c3683M c3683S 1) c3683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3683tl c3683tr (by decide +kernel) c3683tl_closed c3683tr_closed
noncomputable def c3683 : VerifiedNonhalting4 := ⟨c3683M,
  GhostNGram.check_neverHalts c3683M c3683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3683t_closed)⟩
noncomputable def c3684M : Machine 4 := unpackMachine4 15464671217
noncomputable def c3684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc8ccd3037c0df3370f133c4c3100c303003c7cf1
noncomputable def c3684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe300f0fe0ffb03e3fcbff203fb3fe
noncomputable def c3684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3684tl c3684tr
noncomputable def c3684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3684t⟩
theorem c3684tl_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684tl.values = true := by
  decide +kernel
theorem c3684tr_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684tr.values = true := by
  decide +kernel
theorem c3684t_closed : every (GhostNGram.checkLocal c3684M c3684S 1) c3684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3684tl c3684tr (by decide +kernel) c3684tl_closed c3684tr_closed
noncomputable def c3684 : VerifiedNonhalting4 := ⟨c3684M,
  GhostNGram.check_neverHalts c3684M c3684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3684t_closed)⟩
noncomputable def c3685M : Machine 4 := unpackMachine4 15467871217
noncomputable def c3685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c0cbc320fc8cf1f3c40f100c3030c3c7c0d
noncomputable def c3685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe300fc030ffb3fef0f8cfef3f8ffe
noncomputable def c3685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3685tl c3685tr
noncomputable def c3685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3685t⟩
theorem c3685tl_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tl.values = true := by
  decide +kernel
theorem c3685tr_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685tr.values = true := by
  decide +kernel
theorem c3685t_closed : every (GhostNGram.checkLocal c3685M c3685S 1) c3685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3685tl c3685tr (by decide +kernel) c3685tl_closed c3685tr_closed
noncomputable def c3685 : VerifiedNonhalting4 := ⟨c3685M,
  GhostNGram.check_neverHalts c3685M c3685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3685t_closed)⟩
noncomputable def c3686M : Machine 4 := unpackMachine4 15471071217
noncomputable def c3686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c7c0dc0cb0f100c303003c4cf1
noncomputable def c3686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c0333ff3fe3fcbff20ff8ffe
noncomputable def c3686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3686tl c3686tr
noncomputable def c3686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3686t⟩
theorem c3686tl_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tl.values = true := by
  decide +kernel
theorem c3686tr_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686tr.values = true := by
  decide +kernel
theorem c3686t_closed : every (GhostNGram.checkLocal c3686M c3686S 1) c3686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3686tl c3686tr (by decide +kernel) c3686tl_closed c3686tr_closed
noncomputable def c3686 : VerifiedNonhalting4 := ⟨c3686M,
  GhostNGram.check_neverHalts c3686M c3686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3686t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
