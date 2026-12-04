import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1058M : Machine 4 := unpackMachine4 488213497
noncomputable def c1058tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1523bc9af00028e0aaa4000b782aa90000420a694000000006012538000180000108286000548072694
noncomputable def c1058tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bf30bc2f012fcde10bc04bf23bc2f012fc8e10bc001537bc9af12fc8003bc04bf201c2f012fcc210bc0
noncomputable def c1058tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22752995004) c1058tlll c1058tllr
noncomputable def c1058tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1520000a052fcc2f7bc04bf37bdef012fcde17bc04bf201def012fc8e17bc04bf3085ef012fc8ef7bc0
noncomputable def c1058tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1523bc14d40548070535000108414d4054c2107a90001050ca04a92800391d01523841ea4054de107a9
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1058tlrl c1058tlrr
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304830086080) c1058tll c1058tlr
noncomputable def c1058trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5e3bde594a97c2179652a5f785e594a97807796501537bc14d40028e10555000b7841554a978e17965
noncomputable def c1058trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5f7843308a978e10cc22a5f0843308002c20a48e2a5f7bde594a928000382000a0001238a978070cc2
noncomputable def c1058trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727932959077) c1058trll c1058trlr
noncomputable def c1058trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b0bc20ac006de1082b016a3bc20ac0068e1082b2a5f0bc3308a97def0cc2016a01c20ac006c21082b
noncomputable def c1058trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a5b7bde12ca968ef784b2a5b0bde12ca96c21784b2a5a000e12ca96807784b2a5a385e12ca96de1784b
noncomputable def c1058trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24392960043) c1058trrl c1058trrr
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727878405314) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22752986421) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5ef785ee3bdef0bc2171c2e01def7842f01de178421080e1000e108280018000), (unpackWindows 5 3 5 0x152f015254940028000), c1058t⟩
theorem c1058tlll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlll.values = true := by
  decide +kernel
theorem c1058tllr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tllr.values = true := by
  decide +kernel
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22752995004) c1058tlll c1058tllr (by decide +kernel) c1058tlll_closed c1058tllr_closed
theorem c1058tlrl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrl.values = true := by
  decide +kernel
theorem c1058tlrr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlrr.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1058tlrl c1058tlrr (by decide +kernel) c1058tlrl_closed c1058tlrr_closed
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304830086080) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trll.values = true := by
  decide +kernel
theorem c1058trlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trlr.values = true := by
  decide +kernel
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727932959077) c1058trll c1058trlr (by decide +kernel) c1058trll_closed c1058trlr_closed
theorem c1058trrl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trrl.values = true := by
  decide +kernel
theorem c1058trrr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trrr.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24392960043) c1058trrl c1058trrr (by decide +kernel) c1058trrl_closed c1058trrr_closed
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727878405314) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22752986421) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 552213497
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4f3c00c3c300cf3f3c
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330fc3ef337c3230f833e
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 744213497
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f0c8ccdf334c3ef0c4f3cfcf3c3c00c3c300cf00f1
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 808213497
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc32f034ccdf334c3e
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 872213497
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330fbccdf0cbc3e03c7f3cf0c433c00c3c303cf0ccd
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1128213497
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0f33cfccf00f3c3c0f3f03c000c3f03003cc0333c
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf37f00d3c337f0cd033c4f3f1ffcf0f031003c4fff1
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff8303e0fcfbf0fe3ff37ffcdfcf340fcd0ff37f032
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fcfcc3ff33ffcc33f3fc0ccf0f3fc3ccf3f3
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 1192213497
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cc3fef0c8c3e3ff8ccdf0c40f13cf0030f0c033cfcf3ccd
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 3880213597
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd0c3c400f1c03c730f13c0c4f33cfccf0333c000c3f030cccf3f031
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0f33ccccff333f3ccf0333cc33ef0cf8033e0c0f8f03ec0cfb0ccf
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 9000213597
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133e80745b4000abb3b29133eaece5ac4cfa01d16b0000374e1800000000060125380001800000bb386000548074694
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a4a000e8740003976715000146e9c5400069c328101520000a0400000032810001670ca040003b30281
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25416230372) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadd39238002800048e000abb39238054d17674d015345da6e4054d1ba9b90152e5d9d34a928000382
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a663a2eddc002d9cbb772a67672eddc00059d98172a67672fb68a998e8beda2a663a37ba80028e8dd27
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765304514) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22743050681) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa37567668bb397600e8dd397670e8d1d17672c0018000), (unpackWindows 5 3 5 0x1533015254940028000), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25416230372) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765304514) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22743050681) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 10280213597
noncomputable def c1067tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc3fff0fc3c03cf0ff3c00f30ffcc3fc30000c3f030fccc030f0
noncomputable def c1067tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fcff3f03f3c3fcf3ff3c0ccf0f33cfc0f0fc3cff0f3f33c
noncomputable def c1067tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c1067tlll c1067tllr
noncomputable def c1067tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3c7f3313fcc7ff313f0c7fc31ffff0f031fc0c4f331
noncomputable def c1067tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00dff037f3f13ffc7fff13f3c7fcf1fc3c40cf10f3c4f3f1
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1067tlrl c1067tlrr
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1067tll c1067tlr
noncomputable def c1067trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcdfc0c8f3cdfcf34ffcd3f337fccdffc34f0cdfc33403cd
noncomputable def c1067trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e0f0fbfff20c0f8f03efc3cbfcf200ccbf332ffccbf3f2
noncomputable def c1067trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1067trll c1067trlr
noncomputable def c1067trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfefcff8ff3effcfbf0fe3ccfbf33eff0f8033e0ccf83f3e
noncomputable def c1067trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ffccf3cf3ff3cf0333c3ccf0c33cf0cffc33cfccf
noncomputable def c1067trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1067trrl c1067trrr
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1067t⟩
theorem c1067tlll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlll.values = true := by
  decide +kernel
theorem c1067tllr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tllr.values = true := by
  decide +kernel
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c1067tlll c1067tllr (by decide +kernel) c1067tlll_closed c1067tllr_closed
theorem c1067tlrl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlrl.values = true := by
  decide +kernel
theorem c1067tlrr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlrr.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1067tlrl c1067tlrr (by decide +kernel) c1067tlrl_closed c1067tlrr_closed
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trll.values = true := by
  decide +kernel
theorem c1067trlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trlr.values = true := by
  decide +kernel
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1067trll c1067trlr (by decide +kernel) c1067trll_closed c1067trlr_closed
theorem c1067trrl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trrl.values = true := by
  decide +kernel
theorem c1067trrr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trrr.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1067trrl c1067trrr (by decide +kernel) c1067trrl_closed c1067trrr_closed
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 14120213597
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcff0f3fcfcff0c0fbf0cdfc0c80cff003c7f33c3c0c4333c000c3f0303ccf0f0cd
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 16680213597
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f13c337f031003c4f0f13ccf3f33c000c3f0300ccf0f031
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33efc0c8303efc0fbf33e
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 40221217
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15201c145400029b05150000000ca04000360a2810000a928a04057b5ad6c0015e3829b20057c14d6c0000000006012538000180015ea6b5b000548000281
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5b07aa000b0549ea8a928000382000a0001238002a9b07aa000b05360f4002a9ad83d00010549454a92800381d000a382a494002b5ad83d
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56296725) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20a935b0536001c1ad6a9ad829a38280018000), (unpackWindows 4 3 5 0x15254940028000), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56296725) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 40229217
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0fbc3230f833e3334cf1f3c7c3100c3c3003c7ccd
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1320237217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc70f0f0c7c3000c303003c00f1
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc3e33fbc323337ccd30fbcfe
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 2600237217
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff0c8c3ecc3f0f13337c3100c3c3003c7ccd
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 3880237237
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf13033c3100c3030f0c00f1
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc3ef0c80f2c3cbc3e
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 3880237257
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c303033c31
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc3ef0c80f2c3c830f
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 3880237337
noncomputable def c1076tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5be28b21a816f881086a05be28421a816f8d9086a05caa00010316f880006a00000000060165380001805be200006016f880086a0
noncomputable def c1076tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x172a81164345caa84210d172ad9084345caa8b210d172a80084345be28459a816f8d9166a05caa00010d172a8108434
noncomputable def c1076tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578535839392) c1076tlll c1076tllr
noncomputable def c1076tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x248b22d50ab90108b542ae48422d50ab95908b540001645bb20055d916ec85cab64590d00558116ec80156845bb20ab90008b54
noncomputable def c1076tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55800028104aa04591d012aa11647404ab64591d16f8d9086d85be20021b616f881086d85be28421b616f8a2c86d8
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736891800404) c1076tlrl c1076tlrr
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591991166004) c1076tll c1076tlr
noncomputable def c1076trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560021f64ab7a10dc452adf6437114ab7a2cdc452ade000f114ab7800dc4500008b74a04ab28003c1d000a8b774b4ab7810dc45
noncomputable def c1076trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab7a1088a22ade0002288ab780088a22ade0422288ab2800038201568421f64055d9087d901568b21f64002800058e
noncomputable def c1076trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952314841) c1076trll c1076trlr
noncomputable def c1076trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ae48b36b88ab9010dae22ae48436b88ab9590dae22adf645a288ab90003ae22ade8b22288ab781168a22ade845a288ab9000dae2
noncomputable def c1076trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55d9b893f015601e24fc05581b893f015686e24fc0558078917000a04597d8002a1165f6000b64597d80005bba917
noncomputable def c1076trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2452478698) c1076trrl c1076trrr
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736546031778) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x45bb645908b0116459b6435086810d001a8b22c842108021000200018000), (unpackWindows 7 3 5 0x55c8009156f015655940028000), c1076t⟩
theorem c1076tlll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlll.values = true := by
  decide +kernel
theorem c1076tllr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tllr.values = true := by
  decide +kernel
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578535839392) c1076tlll c1076tllr (by decide +kernel) c1076tlll_closed c1076tllr_closed
theorem c1076tlrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrl.values = true := by
  decide +kernel
theorem c1076tlrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrr.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736891800404) c1076tlrl c1076tlrr (by decide +kernel) c1076tlrl_closed c1076tlrr_closed
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591991166004) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trll.values = true := by
  decide +kernel
theorem c1076trlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trlr.values = true := by
  decide +kernel
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952314841) c1076trll c1076trlr (by decide +kernel) c1076trll_closed c1076trlr_closed
theorem c1076trrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrl.values = true := by
  decide +kernel
theorem c1076trrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrr.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2452478698) c1076trrl c1076trrr (by decide +kernel) c1076trrl_closed c1076trrr_closed
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736546031778) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 3880237377
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c303033c31
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3f03e03cb0f200f8c3e
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 3880237437
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3e03cb0f20c3fccdc3c4ccdf0c4030f0c0c3c03c7c32
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 3880237457
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3e03cb0f20c3fccdc3c4ccdf0c4030f0c0c3c03c7c32
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 3880237477
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3e03cb0f20c3fccdc3c4ccdf0c4030f0c0c3c03c7c32
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 3880237597
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f13337ccd30c7c3100c3c3030f00f1
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c3ff0f033c30fc3c803e30fb30f
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 5288237217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c800d3337ccdf0c40f100c3c3000c70f1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0c330f8003c00f0c3
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 5352237217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030c40f1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0c300f8c3e030c30f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 5544237217
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100015654a05334b2acaa801520000a0533480002814cd201b2aa000032acaa8000000006012538000180015201b2aa0054b2acaa8
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13348d959b1015356566c6699d5958254cd2000e6c40548d959b19a663656094002d5958259a4a000dc740028d958252a663656094a99d595825
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520575773) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54806e5174cd201b945c002b2ac4d62a66cab135a699b2ac4d69a660001238a99806c4d62a4a0000e0a6928000382000a000123a699806c4d6
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4cd2cac153ca9555956439a55565590c054b2b054f2a54365590e6950d956432a54000d8ee695000363b0014365590c0055595643
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53150999) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319852661169) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aca8d95655801b00018000), (unpackWindows 8 3 5 0x9a6654cd33480a99a4a54940028000), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520575773) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53150999) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319852661169) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 5672237217
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc0f3f0ff3c033f0fcfc0f0f0fc3c03330000c3f0300fcc0fcf0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffcdfc0c83fcdfcf340fcd3ff340ccd0cf34f0cd3c0c400f1fc334f3cd
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c33330c0f030c0f803033030c3f323fccbf3320ccc8f33203ccbff32
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3cc3ff30f0fc3ccfc3f3f0fc3c300f0cc3c303f0c330f
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 5928237217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c0d3337ccdf0c40f100c3c3030c70f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 5992237217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3ccc3e03cc30ff3370f13337c3100c3c3003c7c32
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 6184237217
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff03c0c43ff0fcfc00ff03ffc03cf00cfc030f0000c3f030033c0f3f0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcdfff340fcd00f34f3cd0ff34f0cdfc334f00d00fc40ff13fc34fccd
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf300fcfc0f333cccc0f3333cc3ffe300cc3cfe0c0f830fe0cff80f33
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3cc3ff30f0fc3c300f0f03ccff3f0fcc0ff3f3fcc330f
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 6248237217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3fc7ff1f034cf1f3c7c3100c3c3003c43f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3f03303cccfe30fbc3ef3fb0f3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 7720237237
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c7f0f1fc0c7fc0c3c0c400f10f033c330030300330000c3f03030cc0fc0c
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffccf8333e3ccf8330f0c0fbf0cdfc0cbfcf10f3c4fcf13c337f03e
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 7720237337
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0df3c7ff1f037f31f333fccf0c40f1
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1091tll c1091tlr
noncomputable def c1091trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f334fcdff37f32
noncomputable def c1091trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ffcfbcfefffbc0f
noncomputable def c1091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1091trl c1091trr
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091trl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trl.values = true := by
  decide +kernel
theorem c1091trr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091trr.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1091trl c1091trr (by decide +kernel) c1091trl_closed c1091trr_closed
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 7720237397
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41832812a4a000dc75355ba6e9b001520000a040000003281000a3732090002cdcc8240000000060125380001800000c830601355806e9b0
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152e9b995ca9acdcc5c2015201b985c0003990617000a0001238002b20c48e2a6b374dcb4054b990ab12a4a0000e08a9a8dcc5c2
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728682542893) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26e98dd37320e9b8037320c9b9837300018000), (unpackWindows 5 3 5 0x1535015254940028000), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728682542893) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 7720237457
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbfcd3337ccd3f37c32
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffe3cfbf3ef3f8c0f
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 7720237477
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbc323f37fcd30c8f32
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffe3cfbf3ef3f8c0f
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 7720237537
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cfcf3ff000f0c3c03c3cf000c3c30fcc03f0
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf13ff3ffc33f3cfc0ff3c31
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffefcf8cfef3f8c0f
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 7720237577
noncomputable def c1096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1096tll c1096tlr
noncomputable def c1096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffff800f33fbcfe3ff8c0f
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tll.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tlr.values = true := by
  decide +kernel
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trl.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096trr.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 9000237217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a4a000dc740028dca8250000000ca0400035ca2810000a828a04059b5ad6b801663729b00059b94d6b80000000060125380001800166a6b5ae00548000281
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35ae5170000e54145c002b9509aa015201b945c00029ae517000a0001238002a9ae9aa000aa6b5d34002b5ad74d2a4a0000e08002b5ae9aa
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731174733) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ca835ae535c01b9ad6a9ad729a37280018000), (unpackWindows 4 3 5 0x15254940028000), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731174733) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 10280237237
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f13c33400f13ccc7f3313c3c4f031fc0c7f030000c3c030fc0303331
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3f0fbfc3e0cc3ff03e030fbf0f2fc0c8f0f20c0f83c3e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 10280237257
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa0a000ec74ab28003b1d01560000a0513580002810000000ca07f568076ec07fea01d91d16538000180000000006010538000180dfea0001033f540000281
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a8280003822aca0000e0b6f7dbb6fe12edf6edbf867b7dbb6fe144f601dbf07f5400039d97fea3b76cd77fa8eddb35017601dbf05ef7dbb6fe1
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659255859997) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36ff8eddada7bdfdb61ff8bbf8003ada9efe000eb69eff8eddadadfea3b41a880028ed0dae000a000163aa89800058e7fea3b41a8aa898ed0dae
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbbfdbb6c579eff6edb15d13580768177bff6edb15f6ffdbb6c5744f7db61ffbf5400768172edfdb61ffa7b7f6d87fe0177db61ff80558076817
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3777414137854) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659255845762) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeddb76c01d80018000), (unpackWindows 21 3 5 0x4f7f2effb7fdeffa27b0177bfd5ffad5139ede5dbf6f7bdef44d602aff544d652acb54140028000), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659255859997) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3777414137854) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659255845762) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 10280237337
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cd0ccc4f331fccc4f00cfc030000c000c3f0300c030f031
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cfc3eff0f8330f0c0f80c3efc0c8f0f2fc3c83c3e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 10280237357
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cbf0cd3c0cbf00d003c4f00d3c334f331fc0c433310c0c40030fc0c3f00c3c0c7f331
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30f3c03ffc3e0c03ff00f0f0fbf03e030f8303efc3c8003e3c0f8fc3e
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 10280237377
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc337f032fccc400f13c337f0310ccc7f00c000c3f0303c0c4f331
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cfc3eff0f8330ffc0f80c3efc3c8303e3c0f83c3e
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 10280237397
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0323c3c8f0cdfccc400f1fc337f0310ccc7f00c000c3f0303c0c4f331
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3c03ff00f0cc3c3c3e3f0fbf03e0c0f8f03e030fbfc3e
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 10280237437
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337f331003c4f0cd3c0c43331000c3f030fc0f0f331
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ffc3e0cc3cf30f030f83c3e3c3cbf0f20c0f8fc3e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 10280237457
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334f331fccc400f13c0c7f031000c3f030fc0f03331
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ffc3e0cc3cf30f030f83c3e3c3cbf0f20c0f8fc3e
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 10280237477
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337f331003c4f0cd3c0c43331000c3f030fc0f0f331
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ffc3e0cc3cf30f030f83c3e3c3cbf0f20c0f8fc3e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 10280237537
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff033fc3cff3f3fcfc0f0f0fc000c3f03003fc3f0fc
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4ff31ffcc400f13ccc7f331ffff0f0310ccc43f31
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc8f3f2fcfc8fff2fc0c8f0f2fc334f3cd3ff37f0f2
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c330f3cc3ff30fff0f833fe030f83c3e3f0f83ffe
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 10280237557
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337f331003c4f0cd3c0c43331000c3f030fc0f0f331
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3ffc3e0cc3cf30f030f83c3e3c3cbf0f20c0f8fc3e
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 10280237577
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c8f0f23c33400f1fc037f0cd3ccc7f0310ccc7f03c000c3f0303c0c7f331
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc03ff0fe3c03c330fff0f83c3e3f0fbf03e0c0f8f03e030f8f0fe
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 10280237597
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2fc337f032fc3c400f13c3c4f0cd3ccc7f0310ccc7f03c000c3f0303c0c7f331
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf3cc3ff33e0cc3ff30f0ccf8fc3eff0f80c3e0c0fbf03e0f0f8f33e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 11624237217
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2abc8def86d0556f833326abc806f86d0000c95ea8400000032812aca000e0741558e0ccc95e76f7bdf0179d806f7c05e7637bdf000044192bb00000000060165380001805e76000df000558000281
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55637c199c155bdf0667002af8324bc0004192617000a38324bc00041926570000c93100eabcbdf0db2002b064977aabc8070db22aca0000e08002800058eaaf237c36c80558070617
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936883050605) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x10649ef80df000e0f7bc6f7806f7c1838300018000), (unpackWindows 7 3 5 0x155e400a82ab015655940028000), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936883050605) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 11944237217
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156c83268400000032810000c40ca04ab2800371d5cee3732b0173bd5ccac0000000006016538000180000106206000558000281
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156cab993c0003990617000a37320bc002d5cc82f2ae6e642ec8000320c4032aca0000e08002800058e000b0621638055806e617
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737049925469) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ccab990655c01b990655cc1b9906200018000), (unpackWindows 5 3 5 0x1573015655940028000), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737049925469) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 12008237217
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28dd574d000b5755d3400041882810000000ca0400039882812aca000dc74059c2aeab00166e642ac0059806eab00000000060165380001800166eabaac00558000281
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe64185c0028dcc82f015601b985c0003aae61700010ab985c002b20c9a20001573100c0028dcc9a22aca0000e08002800058e000b5732688000320c403
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723605325) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x642b57546eab990855ceab8037320cab9837300018000), (unpackWindows 4 3 5 0x15655940028000), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723605325) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 12072237217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1374dc7400000032812aca000dc74000419371d000ec9ba680003ba6e9a0000000006016538000180000ec8326800558000281
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dcc82f0000e9b900c055806e6170000e64185c000320c40300010620e080004dc8382000a0001638000326e403
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26e9c1937320e9b9937006e641837300018000), (unpackWindows 4 3 5 0x15655940028000), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 2) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
