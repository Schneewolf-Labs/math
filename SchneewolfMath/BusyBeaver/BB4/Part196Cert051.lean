import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c4110M : Machine 4 := unpackMachine4 16645495257
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c400dc3300f100c303003330f1
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 16645575257
noncomputable def c4111tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1e2a002b56c8000faad6a96b801e2a000156c8000fa002a96b800016055296b800016ad5296b8000fa056a96b8000fa000096b801e2a056a992401e2aad6a992401e2a00009924000000000018001e2a0000018001e2a002a992400016001296b8
noncomputable def c4111tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x3c552ad6b5aa53c552002b5aa53c552056b5aa53c55200000aa5000000000328101f4e0000048d3c55200015aa5000fa056ad76400016ad52d764000fa002ad764000160012d76401e2aad6b56c8000fa00003764000160552d764000faad6ad764
noncomputable def c4111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33165828380360) c4111tll c4111tlr
noncomputable def c4111trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x70552dce900000aa52dcd9000070012dce901f4ead6b54b501f4e002b54b501f4e056b54b5000000252dcd9002cead6a94b5002ce002a94b5002ce056a94b5000f1ad6adca9000f1002adca9000f1056adca9002ce000094b501f4e000154b5
noncomputable def c4111trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x70252d8e700007aa52d8e700007ad5b9d460000700079d4600007055b9d460000700003897000f10552953600000aa5b9b1e000f100129536000f10000050e0000000065382000004a5b938200000025b9b1e000f1ad529536
noncomputable def c4111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32972659945) c4111trl c4111trr
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1035087133865) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0xad6b5056b5002b500015ad6ad056ad002adad52d0552daa52d0252d0012dad6a9056a9002a9ad5290552900129000090000300000), (unpackWindows 6 4 5 0xfa00016000f101e2a0000700000), c4111t⟩
theorem c4111tll_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111tll.values = true := by
  decide +kernel
theorem c4111tlr_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111tlr.values = true := by
  decide +kernel
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33165828380360) c4111tll c4111tlr (by decide +kernel) c4111tll_closed c4111tlr_closed
theorem c4111trl_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111trl.values = true := by
  decide +kernel
theorem c4111trr_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111trr.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32972659945) c4111trl c4111trr (by decide +kernel) c4111trl_closed c4111trr_closed
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 3) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1035087133865) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 16645583257
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c403dc3300f100c303003330f1
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 16645447277
noncomputable def c4113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3300f100c303003330f1
noncomputable def c4113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ceffc800ef03b3ce
noncomputable def c4113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4113tl c4113tr
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4113t⟩
theorem c4113tl_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tl.values = true := by
  decide +kernel
theorem c4113tr_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tr.values = true := by
  decide +kernel
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4113tl c4113tr (by decide +kernel) c4113tl_closed c4113tr_closed
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 16773447297
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8c3233c7cf1f0cb03103c40cc00c3030c3330f1
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc03fff3bc03f0fc3cecf3bff2cfc8ff2f038fce
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 17413447297
noncomputable def c4115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f230c83f233c40f1c3c7cf130c40ccc33000c00c3030c033c31
noncomputable def c4115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff00fccff00ccfceff3bc330f38ccef3380ceffcbc0ec33b3ce
noncomputable def c4115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4115tl c4115tr
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4115t⟩
theorem c4115tl_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tl.values = true := by
  decide +kernel
theorem c4115tr_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tr.values = true := by
  decide +kernel
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4115tl c4115tr (by decide +kernel) c4115tl_closed c4115tr_closed
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 17669447297
noncomputable def c4116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2c3c4cf1f3c4cccf3300cc00c3030c3300f1
noncomputable def c4116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc03fc0ff3ce3f3bc0e3fcbff20f3bfce
noncomputable def c4116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4116tl c4116tr
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4116t⟩
theorem c4116tl_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116tl.values = true := by
  decide +kernel
theorem c4116tr_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116tr.values = true := by
  decide +kernel
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4116tl c4116tr (by decide +kernel) c4116tl_closed c4116tr_closed
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 16645455337
noncomputable def c4117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c4117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf300ccc33030ccfc000cc03330c
noncomputable def c4117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c4117tll c4117tlr
noncomputable def c4117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3334ff103c4cf1f3c7ff1
noncomputable def c4117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc3cef03bf0ef338fce
noncomputable def c4117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4117trl c4117trr
noncomputable def c4117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c4117tl c4117tr
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4117t⟩
theorem c4117tll_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tll.values = true := by
  decide +kernel
theorem c4117tlr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tlr.values = true := by
  decide +kernel
theorem c4117tl_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c4117tll c4117tlr (by decide +kernel) c4117tll_closed c4117tlr_closed
theorem c4117trl_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117trl.values = true := by
  decide +kernel
theorem c4117trr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117trr.values = true := by
  decide +kernel
theorem c4117tr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4117trl c4117trr (by decide +kernel) c4117trl_closed c4117trr_closed
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c4117tl c4117tr (by decide +kernel) c4117tl_closed c4117tr_closed
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 16645463337
noncomputable def c4118t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3830ff0333403f23c03800f13c3c43330000c3c03030330030d
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4118t⟩
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 2) c4118t.values = true := by
  decide +kernel
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 16645471337
noncomputable def c4119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0fcc00f0c3c0330ccc0c3000c3030f0c0f30
noncomputable def c4119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf10f333cccc300ccc3300f1
noncomputable def c4119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c4119tll c4119tlr
noncomputable def c4119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03bc0e3fcbff2003bccd0fcb0cdffc40cd33373f2
noncomputable def c4119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffffce33ffcff0f3b3cecc3bf0ef338fce
noncomputable def c4119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4119trl c4119trr
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4119t⟩
theorem c4119tll_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tll.values = true := by
  decide +kernel
theorem c4119tlr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tlr.values = true := by
  decide +kernel
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c4119tll c4119tlr (by decide +kernel) c4119tll_closed c4119tlr_closed
theorem c4119trl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119trl.values = true := by
  decide +kernel
theorem c4119trr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119trr.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4119trl c4119trr (by decide +kernel) c4119trl_closed c4119trr_closed
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 16645495337
noncomputable def c4120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc0f30fcc3c3000c303030c0330
noncomputable def c4120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc30f0cfc33c0c003300c303030c
noncomputable def c4120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c4120tll c4120tlr
noncomputable def c4120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc7ff10334cf10f333cc03c7cf1
noncomputable def c4120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f3bfce33ffcce0fcbc0efc383ce
noncomputable def c4120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4120trl c4120trr
noncomputable def c4120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c4120tl c4120tr
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4120t⟩
theorem c4120tll_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tll.values = true := by
  decide +kernel
theorem c4120tlr_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tlr.values = true := by
  decide +kernel
theorem c4120tl_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c4120tll c4120tlr (by decide +kernel) c4120tll_closed c4120tlr_closed
theorem c4120trl_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120trl.values = true := by
  decide +kernel
theorem c4120trr_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120trr.values = true := by
  decide +kernel
theorem c4120tr_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4120trl c4120trr (by decide +kernel) c4120trl_closed c4120trr_closed
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c4120tl c4120tr (by decide +kernel) c4120tl_closed c4120tr_closed
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 16645535337
noncomputable def c4121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc0f30fcc3c3000c303030c0330
noncomputable def c4121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc3c33f0c0333c0c003300c303330c
noncomputable def c4121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c4121tll c4121tlr
noncomputable def c4121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdffc40fd33f7cf1cf300f133c4ff1
noncomputable def c4121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc3cef03bf0ef338fce
noncomputable def c4121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4121trl c4121trr
noncomputable def c4121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c4121tl c4121tr
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4121t⟩
theorem c4121tll_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tll.values = true := by
  decide +kernel
theorem c4121tlr_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tlr.values = true := by
  decide +kernel
theorem c4121tl_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c4121tll c4121tlr (by decide +kernel) c4121tll_closed c4121tlr_closed
theorem c4121trl_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121trl.values = true := by
  decide +kernel
theorem c4121trr_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121trr.values = true := by
  decide +kernel
theorem c4121tr_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4121trl c4121trr (by decide +kernel) c4121trl_closed c4121trr_closed
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c4121tl c4121tr (by decide +kernel) c4121tl_closed c4121tr_closed
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 16645543337
noncomputable def c4122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc30f0f0c033000c303030c3330
noncomputable def c4122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c43cccc300ccc3333cc
noncomputable def c4122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c4122tll c4122tlr
noncomputable def c4122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d3fc7ff130f4f3d
noncomputable def c4122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f3bfce33ffccef03bf0e33383ce
noncomputable def c4122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4122trl c4122trr
noncomputable def c4122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4122tl c4122tr
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4122t⟩
theorem c4122tll_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tll.values = true := by
  decide +kernel
theorem c4122tlr_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tlr.values = true := by
  decide +kernel
theorem c4122tl_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c4122tll c4122tlr (by decide +kernel) c4122tll_closed c4122tlr_closed
theorem c4122trl_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122trl.values = true := by
  decide +kernel
theorem c4122trr_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122trr.values = true := by
  decide +kernel
theorem c4122tr_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4122trl c4122trr (by decide +kernel) c4122trl_closed c4122trr_closed
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4122tl c4122tr (by decide +kernel) c4122tl_closed c4122tr_closed
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 16645551337
noncomputable def c4123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c4123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cccf300cccfc300ccc330cc
noncomputable def c4123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c4123tll c4123tlr
noncomputable def c4123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bcfd0fc80fdf3c4ff1ffc4cfd
noncomputable def c4123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc3ce3c3bf0ef338fce
noncomputable def c4123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4123trl c4123trr
noncomputable def c4123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4123tl c4123tr
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4123t⟩
theorem c4123tll_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123tll.values = true := by
  decide +kernel
theorem c4123tlr_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123tlr.values = true := by
  decide +kernel
theorem c4123tl_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c4123tll c4123tlr (by decide +kernel) c4123tll_closed c4123tlr_closed
theorem c4123trl_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123trl.values = true := by
  decide +kernel
theorem c4123trr_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123trr.values = true := by
  decide +kernel
theorem c4123tr_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4123trl c4123trr (by decide +kernel) c4123trl_closed c4123trr_closed
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4123tl c4123tr (by decide +kernel) c4123tl_closed c4123tr_closed
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 16645575337
noncomputable def c4124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f30fcc30f0f0c033000c303030c3330
noncomputable def c4124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc330f0cfc300ccf03030c003300c303330c
noncomputable def c4124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c4124tll c4124tlr
noncomputable def c4124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f13fc7ff103c4cf1cf30fccff33cf1
noncomputable def c4124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfceff38cfffc3bccef3f43f2f0383ce
noncomputable def c4124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4124trl c4124trr
noncomputable def c4124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c4124tl c4124tr
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4124t⟩
theorem c4124tll_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124tll.values = true := by
  decide +kernel
theorem c4124tlr_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124tlr.values = true := by
  decide +kernel
theorem c4124tl_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c4124tll c4124tlr (by decide +kernel) c4124tll_closed c4124tlr_closed
theorem c4124trl_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124trl.values = true := by
  decide +kernel
theorem c4124trr_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124trr.values = true := by
  decide +kernel
theorem c4124tr_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4124trl c4124trr (by decide +kernel) c4124trl_closed c4124trr_closed
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c4124tl c4124tr (by decide +kernel) c4124tl_closed c4124tr_closed
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 16645583337
noncomputable def c4125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0ccc0f30fcc3c3000c303030c0330
noncomputable def c4125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c73cc03c70ccc03330c03303cc
noncomputable def c4125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c4125tll c4125tlr
noncomputable def c4125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff40fd0fc4ff1ffc4cfd
noncomputable def c4125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffffce33fc3cef03bf0ef338fce
noncomputable def c4125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4125trl c4125trr
noncomputable def c4125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4125tl c4125tr
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4125t⟩
theorem c4125tll_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tll.values = true := by
  decide +kernel
theorem c4125tlr_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tlr.values = true := by
  decide +kernel
theorem c4125tl_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c4125tll c4125tlr (by decide +kernel) c4125tll_closed c4125tlr_closed
theorem c4125trl_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125trl.values = true := by
  decide +kernel
theorem c4125trr_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125trr.values = true := by
  decide +kernel
theorem c4125tr_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4125trl c4125trr (by decide +kernel) c4125trl_closed c4125trr_closed
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4125tl c4125tr (by decide +kernel) c4125tl_closed c4125tr_closed
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 16645591337
noncomputable def c4126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf330cc0f3330ccfc300c0333f30ccc0f30f0c0030c0c0c300cc30f0
noncomputable def c4126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffffce33fc3cefc3bcce3f383f233f7cfdffc4cf1f3c4ff103f7c0e
noncomputable def c4126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4126tl c4126tr
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4126t⟩
theorem c4126tl_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126tl.values = true := by
  decide +kernel
theorem c4126tr_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126tr.values = true := by
  decide +kernel
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4126tl c4126tr (by decide +kernel) c4126tl_closed c4126tr_closed
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 17349447377
noncomputable def c4127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8cf1f3c433203330cc00c3030f0300f1
noncomputable def c4127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffff38cf3f3cc3ce0fc8c0ef038fce
noncomputable def c4127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4127tl c4127tr
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4127t⟩
theorem c4127tl_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tl.values = true := by
  decide +kernel
theorem c4127tr_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tr.values = true := by
  decide +kernel
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4127tl c4127tr (by decide +kernel) c4127tl_closed c4127tr_closed
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 16773447397
noncomputable def c4128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf1f3c43f2c3300f100c303003330f1
noncomputable def c4128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3c0ff0333fffcef0383ce3f38303
noncomputable def c4128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4128tl c4128tr
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4128t⟩
theorem c4128tl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tl.values = true := by
  decide +kernel
theorem c4128tr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tr.values = true := by
  decide +kernel
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4128tl c4128tr (by decide +kernel) c4128tl_closed c4128tr_closed
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 17029447397
noncomputable def c4129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c3300c3033c0cc3c33f000c3030ccc000c
noncomputable def c4129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcf13fc7ff1cf300f103330cc0f30cf1
noncomputable def c4129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c4129tll c4129tlr
noncomputable def c4129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3ce3f3bfcef03bf0e3ccbf320fcbcce
noncomputable def c4129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3ff0fccfff30ffc30c0cf03fc0c03f
noncomputable def c4129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c4129trl c4129trr
noncomputable def c4129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4129tl c4129tr
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4129t⟩
theorem c4129tll_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tll.values = true := by
  decide +kernel
theorem c4129tlr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tlr.values = true := by
  decide +kernel
theorem c4129tl_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c4129tll c4129tlr (by decide +kernel) c4129tll_closed c4129tlr_closed
theorem c4129trl_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129trl.values = true := by
  decide +kernel
theorem c4129trr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129trr.values = true := by
  decide +kernel
theorem c4129tr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c4129trl c4129trr (by decide +kernel) c4129trl_closed c4129trr_closed
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4129tl c4129tr (by decide +kernel) c4129tl_closed c4129tr_closed
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 17413447397
noncomputable def c4130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf33fccffce0f38fce0ccc3f233c7cf1c330030c0c00cc03c7c0e
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4130t⟩
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  decide +kernel
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 17669447397
noncomputable def c4131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333ccccc300ccc3330f0cfc333000c303003c300c
noncomputable def c4131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf23fc7ff1f0c8cf1f3c7fcccf30fcc03c43f1
noncomputable def c4131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c4131tll c4131tlr
noncomputable def c4131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc3333f3bfce30cff0ef33bff20fc8ff2f0383ce
noncomputable def c4131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33ffccfcf3ffccf3f
noncomputable def c4131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c4131trl c4131trr
noncomputable def c4131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4131tl c4131tr
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4131t⟩
theorem c4131tll_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tll.values = true := by
  decide +kernel
theorem c4131tlr_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tlr.values = true := by
  decide +kernel
theorem c4131tl_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c4131tll c4131tlr (by decide +kernel) c4131tll_closed c4131tlr_closed
theorem c4131trl_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131trl.values = true := by
  decide +kernel
theorem c4131trr_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131trr.values = true := by
  decide +kernel
theorem c4131tr_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c4131trl c4131trr (by decide +kernel) c4131trl_closed c4131trr_closed
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4131tl c4131tr (by decide +kernel) c4131tl_closed c4131tr_closed
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 16645455437
noncomputable def c4132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c40cdc3c70fc03c4cf130f003cc0f0c3000c3030f0c00fc
noncomputable def c4132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcfce0f3b3ceff38ff2ffc83f23337ccdcfcbc0e
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4132t⟩
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tl.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tr.values = true := by
  decide +kernel
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 16645471437
noncomputable def c4133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c4cf1f3c40fcc3f3c3000c303030f00f1
noncomputable def c4133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfcec03bc0ecfc8ff2ffc83ce
noncomputable def c4133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4133tl c4133tr
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4133t⟩
theorem c4133tl_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tl.values = true := by
  decide +kernel
theorem c4133tr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tr.values = true := by
  decide +kernel
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4133tl c4133tr (by decide +kernel) c4133tl_closed c4133tr_closed
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 16645495437
noncomputable def c4134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f3c30f033c33f03cc0330ccc0c3000c3030f0c3f30
noncomputable def c4134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc0ff0cfcf3f33fc03f0f3cfcf033c30f3c3cccf30fc
noncomputable def c4134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c4134tll c4134tlr
noncomputable def c4134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343f2cf37ccd0f34fcdc337ff10337cf1c3c4cf13fc4ccd
noncomputable def c4134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3f3bfcef3ffcce0f3bc0e3fcbff2fc3b3ce
noncomputable def c4134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4134trl c4134trr
noncomputable def c4134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4134tl c4134tr
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4134t⟩
theorem c4134tll_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tll.values = true := by
  decide +kernel
theorem c4134tlr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tlr.values = true := by
  decide +kernel
theorem c4134tl_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c4134tll c4134tlr (by decide +kernel) c4134tll_closed c4134tlr_closed
theorem c4134trl_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134trl.values = true := by
  decide +kernel
theorem c4134trr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134trr.values = true := by
  decide +kernel
theorem c4134tr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4134trl c4134trr (by decide +kernel) c4134trl_closed c4134trr_closed
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4134tl c4134tr (by decide +kernel) c4134tl_closed c4134tr_closed
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 16645535437
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c7c3c03f3c3000c303030f30fc
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfceffcbc0e0fcb3f23fc83ce
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 16645543437
noncomputable def c4136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4c3df0f4cf103c70f1f3c70fc30f00fcf0c0030c0c0c30c0f3c31
noncomputable def c4136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cffcf3bcce0f38fcef038ff2ffc83f233f7cfdcfc8cce
noncomputable def c4136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4136tl c4136tr
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4136t⟩
theorem c4136tl_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tl.values = true := by
  decide +kernel
theorem c4136tr_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tr.values = true := by
  decide +kernel
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4136tl c4136tr (by decide +kernel) c4136tl_closed c4136tr_closed
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 16645551437
noncomputable def c4137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf133f40f1c3c4cf130f00fc00c3030f0c30fc
noncomputable def c4137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfceffcbc0e0fcb3f23fc83ce
noncomputable def c4137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4137tl c4137tr
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4137t⟩
theorem c4137tl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tl.values = true := by
  decide +kernel
theorem c4137tr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tr.values = true := by
  decide +kernel
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4137tl c4137tr (by decide +kernel) c4137tl_closed c4137tr_closed
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 16645575437
noncomputable def c4138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fff00f1cff3cfc0ff0ffcc3f3c3c03f3c3000c303030f0cfc
noncomputable def c4138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3f383cecf3bfceffcb3f23fcbcfdf3c4cfd0fcbc0e
noncomputable def c4138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4138tl c4138tr
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4138t⟩
theorem c4138tl_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tl.values = true := by
  decide +kernel
theorem c4138tr_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138tr.values = true := by
  decide +kernel
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4138tl c4138tr (by decide +kernel) c4138tl_closed c4138tr_closed
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 16645583437
noncomputable def c4139tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c03f30fcf0c303c00c303030c0c3c
noncomputable def c4139tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1cff0ffcfff0cf1
noncomputable def c4139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4139tll c4139tlr
noncomputable def c4139trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ffdfff43f2f3f43fd03f70fd33f73fd
noncomputable def c4139trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcf38fcef03bcce0f3bfce
noncomputable def c4139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4139trl c4139trr
noncomputable def c4139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4139tl c4139tr
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4139t⟩
theorem c4139tll_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tll.values = true := by
  decide +kernel
theorem c4139tlr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tlr.values = true := by
  decide +kernel
theorem c4139tl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4139tll c4139tlr (by decide +kernel) c4139tll_closed c4139tlr_closed
theorem c4139trl_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trl.values = true := by
  decide +kernel
theorem c4139trr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139trr.values = true := by
  decide +kernel
theorem c4139tr_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4139trl c4139trr (by decide +kernel) c4139trl_closed c4139trr_closed
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4139tl c4139tr (by decide +kernel) c4139tl_closed c4139tr_closed
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 16645591437
noncomputable def c4140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf133f40f1c3c4cf130f00fc00c3030f0c30fc
noncomputable def c4140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfceffcbc0e0fcb3f23fc83ce
noncomputable def c4140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4140tl c4140tr
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4140t⟩
theorem c4140tl_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tl.values = true := by
  decide +kernel
theorem c4140tr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tr.values = true := by
  decide +kernel
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4140tl c4140tr (by decide +kernel) c4140tl_closed c4140tr_closed
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 16645455457
noncomputable def c4141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c4c0dc3f00f100c303003f30f1
noncomputable def c4141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4141tl c4141tr
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4141t⟩
theorem c4141tl_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tl.values = true := by
  decide +kernel
theorem c4141tr_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141tr.values = true := by
  decide +kernel
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4141tl c4141tr (by decide +kernel) c4141tl_closed c4141tr_closed
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 16645495457
noncomputable def c4142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4c0d03c70f133c40fcc3f003c00c3030c0f0c31
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffcf38fceff380cec33bff2cfc8ff2f0383ce
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4142t⟩
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 16645503457
noncomputable def c4143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3830ff3c03b300d00fc800ce3c3c43031003c4003c000c3c030303f0c00d
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c4143t⟩
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 2) c4143t.values = true := by
  decide +kernel
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 16645511457
noncomputable def c4144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c4c0dc3f00f100c303003f30f1
noncomputable def c4144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0383ceffc800ec03b3ce
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4144t⟩
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tl.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tr.values = true := by
  decide +kernel
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 16645535457
noncomputable def c4145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7cf130f70f1f0c40f133c70fcf0f00fc00f0030c0c3c30c0f0c31
noncomputable def c4145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cffcf3bcce0f38fcec33bc0e0338ff20fcb3f2ffc8cce
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4145t⟩
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  decide +kernel
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 16645543457
noncomputable def c4146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f43f233c40f1c3c7cf130c40fcc3f003c00c3030c0f3c31
noncomputable def c4146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcfce0f3b3ceff3b0ce333bc0e3fcbff2033bcce
noncomputable def c4146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4146tl c4146tr
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4146t⟩
theorem c4146tl_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tl.values = true := by
  decide +kernel
theorem c4146tr_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tr.values = true := by
  decide +kernel
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4146tl c4146tr (by decide +kernel) c4146tl_closed c4146tr_closed
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 16645575457
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce3fcbff2f03b3ce
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 16645583457
noncomputable def c4148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fccff0c31c0f00fc00c303000f30fc
noncomputable def c4148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdffc4c3d03f73f133c7cf10fc4ff1
noncomputable def c4148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c4148tll c4148tlr
noncomputable def c4148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce3fcbff2f0383f20ff73fd3ff73f2
noncomputable def c4148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcfcef3383cecf3bfce
noncomputable def c4148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c4148trl c4148trr
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4148t⟩
theorem c4148tll_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tll.values = true := by
  decide +kernel
theorem c4148tlr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tlr.values = true := by
  decide +kernel
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c4148tll c4148tlr (by decide +kernel) c4148tll_closed c4148tlr_closed
theorem c4148trl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trl.values = true := by
  decide +kernel
theorem c4148trr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trr.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c4148trl c4148trr (by decide +kernel) c4148trl_closed c4148trr_closed
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 16645591457
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f43f2c3c4cf1f3c70fc30c403c00c303003f00f1
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3ce3f3bfce033b0ce3fcbff2f0383ce
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 16645599457
noncomputable def c4150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c4c3dc3f00f100c303003f30f1
noncomputable def c4150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fffce03ff0ff0f3b3ceffc8c0ef038fce
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4150t⟩
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  decide +kernel
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 16645447477
noncomputable def c4151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3f00f100c303003f30f1
noncomputable def c4151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ceffc8c0ef03b3ce
noncomputable def c4151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4151tl c4151tr
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4151t⟩
theorem c4151tl_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tl.values = true := by
  decide +kernel
theorem c4151tr_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tr.values = true := by
  decide +kernel
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4151tl c4151tr (by decide +kernel) c4151tl_closed c4151tr_closed
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 16773447497
noncomputable def c4152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3233c7cf133cb03103c40fc00c3030c3f30f1
noncomputable def c4152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0ff3ce3f3bc0e3fcbff20f3bfce
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4152t⟩
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152tl.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152tr.values = true := by
  decide +kernel
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 17413447497
noncomputable def c4153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcf1c3c4cf1f0cb0fcf0c703c00c303003f00f1
noncomputable def c4153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33ff38c3330fc3cecf38cceffcbc0ef338fce
noncomputable def c4153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4153tl c4153tr
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4153t⟩
theorem c4153tl_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tl.values = true := by
  decide +kernel
theorem c4153tr_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tr.values = true := by
  decide +kernel
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4153tl c4153tr (by decide +kernel) c4153tl_closed c4153tr_closed
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 16645455537
noncomputable def c4154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03c70fcc0f00fc0ff03f03fc0cf000c3030f3c3ff0
noncomputable def c4154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfcef3383ceff3bfcd0fc83cdf3c43f13f37c0e
noncomputable def c4154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4154tl c4154tr
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4154t⟩
theorem c4154tl_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tl.values = true := by
  decide +kernel
theorem c4154tr_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tr.values = true := by
  decide +kernel
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4154tl c4154tr (by decide +kernel) c4154tl_closed c4154tr_closed
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 16645471537
noncomputable def c4155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f03f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c4155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4cf1f3c43f1cff00f103f30fc0ff30f1
noncomputable def c4155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c4155tll c4155tlr
noncomputable def c4155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03b3f23fcbff23f37fcdffc43cdcf343f2
noncomputable def c4155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcf38fcec33bcce0f3bfce
noncomputable def c4155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4155trl c4155trr
noncomputable def c4155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4155tl c4155tr
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4155t⟩
theorem c4155tll_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tll.values = true := by
  decide +kernel
theorem c4155tlr_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tlr.values = true := by
  decide +kernel
theorem c4155tl_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c4155tll c4155tlr (by decide +kernel) c4155tll_closed c4155tlr_closed
theorem c4155trl_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155trl.values = true := by
  decide +kernel
theorem c4155trr_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155trr.values = true := by
  decide +kernel
theorem c4155tr_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4155trl c4155trr (by decide +kernel) c4155trl_closed c4155trr_closed
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4155tl c4155tr (by decide +kernel) c4155tl_closed c4155tr_closed
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 16645479537
noncomputable def c4156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff0ffc303cf3c03f000c303033c33f0
noncomputable def c4156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373f13fc7ff133c7cf1cff00f1c3c43f1
noncomputable def c4156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4156tll c4156tlr
noncomputable def c4156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f38c0ef038ccecfc8ff23f37fcd0fcbff2
noncomputable def c4156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3f3bfce03ffcff
noncomputable def c4156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c4156trl c4156trr
noncomputable def c4156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4156tl c4156tr
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4156t⟩
theorem c4156tll_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tll.values = true := by
  decide +kernel
theorem c4156tlr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tlr.values = true := by
  decide +kernel
theorem c4156tl_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4156tll c4156tlr (by decide +kernel) c4156tll_closed c4156tlr_closed
theorem c4156trl_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156trl.values = true := by
  decide +kernel
theorem c4156trr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156trr.values = true := by
  decide +kernel
theorem c4156tr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c4156trl c4156trr (by decide +kernel) c4156trl_closed c4156trr_closed
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4156tl c4156tr (by decide +kernel) c4156tl_closed c4156tr_closed
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 16645495537
noncomputable def c4157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0cf0f3c03f0ccc00f000c30300cc30f0
noncomputable def c4157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfcccf0f3cffc303c0cf3f3c
noncomputable def c4157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c4157tll c4157tlr
noncomputable def c4157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343f13fc7ff103c4cf1cff0ffcfff3cf1
noncomputable def c4157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfceff38cfffc3bcceff343f2f0383ce
noncomputable def c4157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4157trl c4157trr
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4157t⟩
theorem c4157tll_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tll.values = true := by
  decide +kernel
theorem c4157tlr_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tlr.values = true := by
  decide +kernel
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c4157tll c4157tlr (by decide +kernel) c4157tll_closed c4157tlr_closed
theorem c4157trl_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157trl.values = true := by
  decide +kernel
theorem c4157trr_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157trr.values = true := by
  decide +kernel
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4157trl c4157trr (by decide +kernel) c4157trl_closed c4157trr_closed
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 16645535537
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0ff33fc33f00fcc3f3cfcffc03f03fc0cf000c3030f3c303c
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffff38cff0f3bc0ef338fcefff43fd3ff7cf103c4cf10fc43f2
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 16645543537
noncomputable def c4159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c4159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffff38cff0f38ccef338fce0fc8ffdfff7cfdf0f4cfd0ff7c0e
noncomputable def c4159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4159tl c4159tr
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4159t⟩
theorem c4159tl_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tl.values = true := by
  decide +kernel
theorem c4159tr_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tr.values = true := by
  decide +kernel
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4159tl c4159tr (by decide +kernel) c4159tl_closed c4159tr_closed
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 16645551537
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfcef3383ceff383f2f038ffd0fc43fdfff4cce
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 16645559537
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcfceff3bcfff3383f2f038ffd0fc43fdfff43ce
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 16645575537
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc0ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3f3bcce0f3bfce0fc8ffdfff43f133c7cf10ff7c0e
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 16645583537
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03c70fcc0f00fc0ff03f03fc0cf000c3030f3c3ff0
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfcef3383ceff3bffd0fc83fdf3c43f13ff7c0e
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 16645591537
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03c70fcc0f00fc0ff03f03fc0cf000c3030f3c3ff0
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfcef3383ceff3bffd0fc83fdf3c43f13ff7c0e
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 16645447557
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c73fc03c4cf103f30fc00c3030c0f03fc
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfceff38cfff03bcce3fc7ff10fc83ce
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 16645447577
noncomputable def c4166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffce33fc3ceffcbc0e3f383f233c7cf1c3f0030c0c00fc03c4ff2
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4166t⟩
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  decide +kernel
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 17029447597
noncomputable def c4167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ccfc303c0cf333000c30300cc30f0
noncomputable def c4167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c43fcfcf00fcc3f33fc
noncomputable def c4167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4167tll c4167tlr
noncomputable def c4167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f38f0e0fc8c0ef03bf0e
noncomputable def c4167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccfff3fcfc3330fcc30f0ffc3
noncomputable def c4167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c4167trl c4167trr
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4167t⟩
theorem c4167tll_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tll.values = true := by
  decide +kernel
theorem c4167tlr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tlr.values = true := by
  decide +kernel
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4167tll c4167tlr (by decide +kernel) c4167tll_closed c4167tlr_closed
theorem c4167trl_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167trl.values = true := by
  decide +kernel
theorem c4167trr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167trr.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c4167trl c4167trr (by decide +kernel) c4167trl_closed c4167trr_closed
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 17349447597
noncomputable def c4168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038ccef3c40f133c43f233f00fcc3f303c00c3030f0f3cfc
noncomputable def c4168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcffffcccff0fffcf30fcffce0f38fce33ccff3
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4168t⟩
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tl.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tr.values = true := by
  decide +kernel
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 17669447597
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2f3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcff3ffcc3fff3cffce33cc3ce333bcce3f383f3
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 16712663217
noncomputable def c4170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2c33400d0337c3233c40f1c3c403100c3030c0c7cf1
noncomputable def c4170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fffcef00fc3fcf3bc0e0f38ff20fcb3f2ffc8fce
noncomputable def c4170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4170tl c4170tr
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4170t⟩
theorem c4170tl_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tl.values = true := by
  decide +kernel
theorem c4170tr_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tr.values = true := by
  decide +kernel
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4170tl c4170tr (by decide +kernel) c4170tl_closed c4170tr_closed
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 16712671217
noncomputable def c4171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2f0c80cdc3340f233c40f1c3c403100c3030c0c7cf1
noncomputable def c4171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fffcef00fc3fcf3bc0e0f3bff2cfc8ff20038fce
noncomputable def c4171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4171tl c4171tr
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4171t⟩
theorem c4171tl_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tl.values = true := by
  decide +kernel
theorem c4171tr_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tr.values = true := by
  decide +kernel
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4171tl c4171tr (by decide +kernel) c4171tl_closed c4171tr_closed
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 16712679217
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8c3203370cdf0cb0f133c703100c303003c7cf1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc03fff3bc03f0fc3cecf3bff2cfc8ff2f038fce
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
