import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1054M : Machine 4 := unpackMachine4 18945959457
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cdf0370f13034ccdf3f30fc33f3cf000c0cf003f00f1
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f30cfc3330fcff2ffc83f23f37fcdcfcb033
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 18945959497
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c00fcc3f3cfc
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcc33cfc8ff2ffcbc33
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 18945959537
noncomputable def c1056tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb68137bb400257bdeeb0ee58137bb4049604deed000926f7bac000000006000770009bac01dc9bdeeb00775ef7bac
noncomputable def c1056tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5a9bdeed24b6a6f7bb45b5a9bdeed0125a6f7bb45b5a04deed1ad68137bb43b969bdeed1cb6a6f7bb4
noncomputable def c1056tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522891910068) c1056tlll c1056tllr
noncomputable def c1056tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb68009bd4000e04de2e0003def78b800017bde3216d6def7bb404977bdeed1cb6def7bb492db7bdeed1ad6def7bb4
noncomputable def c1056tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17bc6474003def171500009bc64740005ef12815b5a0026f51ad68009bd40000000ca040038003715
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522890673108) c1056tlrl c1056tlrr
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023778192308) c1056tll c1056tlr
noncomputable def c1056trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x901375c792da0002a9d6d68000aa76b5a0002a9dada800048300017894e08ee580004835b6a000120c077000058f
noncomputable def c1056trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5a0025b7e4b680096df5b5a0025b7c12580096df00249bdd71c0775ef75c700257bdd71dcb680096df
noncomputable def c1056trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31984678343) c1056trll c1056trlr
noncomputable def c1056trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72da9bddb7cee5a6f76df04969bddb7d6d681376df049604ddb7dcb681376df92da04ddb7dad681376df
noncomputable def c1056trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5b7bddb7e4b6def76df5b5b7bddb7c125def76df5b5a9bddb7dad6a6f76df3b977bddb7dcb6def76df
noncomputable def c1056trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2522931492575) c1056trrl c1056trrr
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023679887071) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17bdd37b8137bde200240018000), (unpackWindows 10 3 5 0x900ee6b5ab6b64b6b96d0496772c0038000), c1056t⟩
theorem c1056tlll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlll.values = true := by
  decide +kernel
theorem c1056tllr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tllr.values = true := by
  decide +kernel
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522891910068) c1056tlll c1056tllr (by decide +kernel) c1056tlll_closed c1056tllr_closed
theorem c1056tlrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrl.values = true := by
  decide +kernel
theorem c1056tlrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlrr.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522890673108) c1056tlrl c1056tlrr (by decide +kernel) c1056tlrl_closed c1056tlrr_closed
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023778192308) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trll_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trll.values = true := by
  decide +kernel
theorem c1056trlr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trlr.values = true := by
  decide +kernel
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31984678343) c1056trll c1056trlr (by decide +kernel) c1056trll_closed c1056trlr_closed
theorem c1056trrl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrl.values = true := by
  decide +kernel
theorem c1056trrr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trrr.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2522931492575) c1056trrl c1056trrr (by decide +kernel) c1056trrl_closed c1056trrr_closed
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023679887071) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 18945959577
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33c0fcff20fcb3f2ffcb0f133370fc00c00fc03c7ccd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 18945959597
noncomputable def c1058tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f0fc03ff0cffc0c3f330fc000c00ff0303f0f0fc
noncomputable def c1058tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfccf033fc0cc33f300fc80ff20c33433cd0ff373033
noncomputable def c1058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1058tll c1058tlr
noncomputable def c1058trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fcc0ff0c3ff30ffcc0fcf03f0ffcf3ff3300fff03f
noncomputable def c1058trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffccfffcfffcffffccffcf3ff00ffcc3ff0cffff3ff
noncomputable def c1058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1058trl c1058trr
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1058t⟩
theorem c1058tll_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tll.values = true := by
  decide +kernel
theorem c1058tlr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tlr.values = true := by
  decide +kernel
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1058tll c1058tlr (by decide +kernel) c1058tll_closed c1058tlr_closed
theorem c1058trl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trl.values = true := by
  decide +kernel
theorem c1058trr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058trr.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1058trl c1058trr (by decide +kernel) c1058trl_closed c1058trr_closed
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 19009959217
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fffcb3f23fc8c33f3370cd33370f100c00f103343f2
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 19093159217
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f380fce303383ccd00fc803ce0c33400f1033c40f30000c033300fcc00ccd
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cff3ff3300fcc33fccfcf3cf30cfcf30f3cc0cc30f30f3cc3ff3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 20481959217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfcd0fc80ff33340f10fc43f000c0cf03fc03cd
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 21765159237
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33343f20f380f100c000c0330cf1
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 21765159277
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc800e0f38cf100c00cc03c4ccd
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 21765159297
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc83ce00fccf100c00cc03c4ccd
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 21765159337
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3f20f3b03f03c4cf100c03300330ccd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 21765159377
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0cc83f20f38cf100c00cc03c4ccd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21765159437
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccd0fc83ce03f00f100c3c3030f0cf1
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 21765159477
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc3f230383ce03c4cf100c303003f0ccd
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 21765159497
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30fc3f20f3803f33c40cd00c00fc03c4ccd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 21765159537
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc8ccd3f343ce0fc40f133c40fc00c03f00ff0ff1
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 21765159557
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0f38fcd0fcb03f3fc4cf10fc43fc00c00fc03c4ccd
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 21765159577
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20f38cf100c00fc03c4ccd
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 21768359217
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0fc83ce00fc0cd00c00f133c4ccd
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 21771559217
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cec0fc3f200380ce33c4ccd00c0c3103c4032
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 21774759217
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc3cec0ff0ff3f34ff13334cf100c00f10fc43f2
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 21781159217
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0fc83ceccfcff133340f100c033033c4fcd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 21787559217
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83cec0fcccd3f34cf100c00f13fc4332
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 21854759217
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0f38fcd0fc83033fc4cf10fc43f000c00f003c4ccd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 22174759217
noncomputable def c1079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0f38303ccfcccd3f34cf100c00f13fc43f2
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  decide +kernel
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 22494759217
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0fc4ff133340f100c0cf03fc0cf1
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0fc83ce0ccc0ff
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 22814759217
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0ccc3f20f3b03f33343f13fc40f100c00f033c4fcd
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 21797159237
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c4cf1f3c7ccc00c300c33300f1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefffbff20fcb3f23fc83fe
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 21797159277
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334cf1f3c40cdf3300f100c0c3033330f1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff3fe3ffbffeffcb03e0fcb3f23fc83fe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 21797159297
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0ccc03c4ccd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 21797159337
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3f20ffb03f03c4cf100c030c3330ccd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 21797159377
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cf10fc4ff13330fcc00c0cf03fc00f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3fe3f343f20cfb03f
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 21797159397
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc3fec0fc33f33c4ccd00c0ccc03c43f2
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 21797159437
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffe0fc8ccdf3343fe33c7cfc03c7c3c00c3c3033f3cf1
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 21797159477
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef0fbccd0fc83fef3c40f133c4cfc00c3c30f3f0ccd
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 21797159497
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc83fec0fccf100c0cfc03c4ccd
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 21797159537
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f23334fcd0ff83f103c4cf10ff00300fc0cfc3ff0ff1
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21797159557
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13fc40f100c0cfc3ff0cf1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f343f20ff80ff
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 21797159577
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0cfc03c4ccd
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 21797159597
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff0ff8fcd0fcb03f3fc4cf10fc4ffc00c0cfc03c4ccd
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21800359217
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc83fe33c403003c4ccd
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 21803559217
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef3fbc3e33f83fef0cbcf133340f100c3c3133c43f2
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 21806759217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccd0f343f100c00f133c4ff1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0ffb03f03fccff
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 21813159217
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3fe3f343f2c0fc3f13fc40f100c03f033c4ccd
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 21816359217
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fc83fec0fcff13334cf100c00f10fc4fcd
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21819559217
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3f20ffb03f3fc4ccd00c00f133c4fcd
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 22206759217
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3fe0f0f33f3f34ff133340f100c033033c43f2
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 22846759217
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f33343f13fc40f100c03f033c4fcd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 23105959217
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f3fc83f2cfcbff233c8ccdf3370f100c00f1f037cf2
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 23425959217
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300ffcf203c8cf20fc8ccdf0340cd03c403030c3c303037ccd
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 23637159217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20033830f20c3343ccd0f3c8f00d3f03400f1000c00330033c4f30d
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fcc33f300fc303f330fcf303f030cfc033c00fcc03f0c0fccc3
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 23745959217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3c4c0d00c0c3003c7c0d
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c0cc03f0fcb3f2c3c8cf2f3c8ff2
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 23829159217
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f1cc034f330000c03330cccc33031
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3340ccdccc34f30d0c334cccd
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033b3cf200fcbccf2cc3c80cf2333c83cf2
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033fc0cffc0f3300cfc033303ccc03f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 23861159217
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f23ff37ffcdfcf37f0cd3cf343fcdfc03400f13c037f3f0000c0f3f0cc0c430cd
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3fff00ffc033300ffc0fffffc83ff23ffc8f3f2fc3c803f2fcfcbc0fe
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 23937959217
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc33f0cfff2cfc8ff2c0cfcf2f334cf2f03403003c70f133343f2
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 24065959217
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340f100c0cf0f3c3c0d
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcff233cbcf20fcbff2
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 24277159217
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c830cd0f33430f2033c4f00d000c00f30003c4ff0d
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc03f33cfc33fff0fcfcff303f3bc0333c3ccfff3
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 24385959237
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ffff2cfc8ff2330cccdf3340f100c300cc3c43f2
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 24385959257
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23034ccdf3340f100c300c00c70f1
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30fff20fcb3f23fcb003
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 24385959297
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f000cff2ffc8cc30fc8ccdf3340f100c300cc3c73f2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 24385959337
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0fc80c3330c0f1033400c00c0c30c030ccd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 24385959437
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3cfc8ff2ffcb0c3
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 24385959537
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff330c3c30f34fcd0fc8fc3
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 24385959577
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ccdf3370f100c303c03c7c0d
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30fff20fcb3f23fcb003
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 24385959597
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c4030c0f0ccd
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 24517159217
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ff00e3fcbff2330fccd0fcb0f100c00f133373f2
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 24533159217
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc0380c3330cccd0fc80f100c0c30033400e
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 24549159217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f2c3c40cd00c0c3003c70cd
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3ffc803ec0fb0c3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 24565159217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c0f8ccd0f34fcd3fc00f100c0cf00fc03f1
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff330c3c3c3f83fecff8fc3
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 24705959237
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c3f2330f03f33340f10fc43f000c00f00c30fcd
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 24705959257
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c40300c30ccd
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 24705959277
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cd3cc030c00c0c300cc00f1
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f030f0c30fcb003cc0ccc3
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 24705959297
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0c3330f03f03c4ccd00c03300c303f2
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 24705959337
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fcccd00c030c03c43f2
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 24705959357
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f13034f0d3cc030c00c0c300cc0031
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f030f0c30fcb003cc0ccc3
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 24705959397
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f000ccc3c0fcccd00c030c03c43f2
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 24705959437
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c4ccd0f34ff000c033033c033c
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03f330c3c33f0f33f
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 24705959477
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdf037f3c03c7f0d0cf0f30fcc3c3000c0c300cc0f3c
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f330fcc3c0ff303030c3f233cbcf2c00f0c3
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 24705959497
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c40300cf0ccd
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 24705959537
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccc33f0f33f3f343f1333433c00c00f003c43f2
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 24705959557
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fcccd00c033c03c43f2
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 24705959577
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cd3cc033c00c0c300cc00f1
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f030f0c30fcb003cc0ccc3
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 24705959597
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0c3330f03f03c4ccd00c03300cf03f2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 24789159217
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d0cc4f3100c033030c40f1
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc30ccc3c0ff3030fc80cec00c0c3
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 24821159217
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd03c8f0d303430d3334f3103c4c3100c03f00cc43f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0cfc3ccff0c3330f30303fb003030c3c3
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 24837159217
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c30e330f03f3f343f133343f000c00f003c43f2
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 24853159217
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fc3f200c00f1333430e
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 24885159217
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccc33f0f33f0fc8ccd3f340f100c00f00fc433e
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 25025959337
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33343f233cfc0c00c000c30300f1
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 25025959537
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf33334fcd0fc8ff3
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 25109159217
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f1cc034f330000c03330cccc33031
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3340ccdccc34f30d0c334cccd
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cfc0f30c3cfc0333033bc0ce300ccc0f3
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033fc0cff3cf3333cfccf30f3ccc03f
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 25141159217
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f23ff37ffcdfcf37f0cd3cf343fcdfc03400f13c037f3f0000c0f3f0cc0c430cd
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3fff00fffff3300ffc0ff0ffccf3f3fcfccf0f3f00cc30f3fc3ccfff3
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 25189159217
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3e33cfcf33337ccd00c3c3003c43f2
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 25345959237
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33343f233cc3cc00c000c03300f1
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 25345959257
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f34fcd03c43f100c03f00f300cd
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f33cc3f33fcf03f
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 25345959297
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0fccff303fc3f23334fcd03c40300fc03cc0fc4cf3
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 25345959337
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f33ccff3ccfcccd3f343cc00c033003c43f2
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 25345959357
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f340f23334c0d3c343cd03c43cc0cc43f000c0cf03fc03f1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 25345959397
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff3fcc33333cf03f3f343f133343cc00c00f003c43f2
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 25345959437
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf3f3340f133343f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 25345959457
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cf303c40300ff0ccd
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 25345959497
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f340f100c03f00ff03f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ff0fccff3c0fccff
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 25345959537
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff30fc8cf3c0fc3f133343fc00c03f003c4fcd
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 25345959557
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff33ccff3c0fcccd3f340f100c03fc0fc43f2
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 25345959577
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffccf33fcf03f3334fcd00c03fc03c43f2
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 25345959597
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3fcccf30fcf03f3f343f133343fc00c03f003c43f2
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 25409959217
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc3f33fcc0ff0fc83cd3f343f100c00f13334cf3
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 25493159217
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f33ccff3ccfcfcd0fc80f100c033033343ce
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 25525159217
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff30ff8cf3c0fcccd3f340f100c03f00fc43f2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1294775277
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800f00c80f20fc80f1303430c00c000c30c4ccd
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 3854775277
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800f00c80f20fc80f1303430c00c000c30c4ccd
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 14094775277
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cc3030300c03030cc0cc0030c330000300330000c03030c0cc0c00c
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc3400cdcc0343cf10c034330dc33c430f1033c400f10c0c73031c03c4ccf1
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2c03c8c0f2c0cc8c03200cc800f2000cb3ccd3f334f0cd0c33730cd0f3370032
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff000fc03cec0f3b003fc033833f20033b03f2333c803f230fc8c0ce
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xccc00), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 16654775277
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccdf0c40f1c3c730c3c3300c00c000c0c30c31
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f033b0ce33383f2cfc80f200c8c32c3c8ff2
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 862775277
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d33370f130c40f13034f0c0c3330c3030030003300cf033f0c
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33c33bff20338333cfcbcf20fcb0f2c0c80f233c8ff2
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1326775277
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d33370f130c40f133c430ccc3000c00c3030c030f0c
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccfc3f83fecffb3f23fcb0f200c80f20fc80fe
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 3886775277
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3334c3103c70f10c3330c00c000cc030f0c
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cff203fb0fec3c83f200cb03203cb3f2
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 14126775277
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe30fc0f233340320fc8c3103c400c00c3c300c30c0d
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 16686775277
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f13034c3100c000c0c33c31
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef0c80f20fc8cfe
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 766775277
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf334c0d33340f1f330c31c3c7f0ccc30f0cf030030003300c0c30ccc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3f8cf30fcf03e3fcbff20fcb03203cb0f2cfc80fe
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 65975297
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3f2000c0f100c000c0c30ccd
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 197175297
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30fc800e03c40300c30ccd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 229175297
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c433f00ffc0030c03cc030f0000c0303000cc03cf0
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c033e03cf800c303f3403f20c3343ccd00f34003e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 14337975297
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c433f00ffc0030c03cc030f0000c0303000cc03cf0
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0cc3000fc033f03f3403f20c3343ccd00f3400c3
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 705975297
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c003c7300c00c30330c0ccc33330000c3303000cc0300c
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f3333343ccd3033430cd0333403f2
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 773175297
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccccd0fc80ce30c40f100c000c0c30c0d
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 805175297
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13034f0c30c40f1303030c00c000cc03330c
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33fc80fef3343f2cfcb0fe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 869175297
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f230f80f100c3c300c30ccd
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 3457975297
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdc0c40f1c3c730c3c33c0c00c0c0c0c33f0c
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f30cfc3303ccff2ffc83f233cbcf2cfcb033
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 9857975297
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3f203cc00d00c030c03c4ccd
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14977975297
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f203cc0f100c3c300c30ccd
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 21377975297
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0f300f10fc430c00c00f00fc00cc
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f0fc80f30fccc3f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 22657975297
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3f203ccc3f03c40cd00c03300c30ccd
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 3854775377
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0cce0003c03f2030c800f20033830cd003c4300d0c0c4003000030030c0ccc40032
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 14094775377
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313fc030c30c4f3000c0c300cc0cf0
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0fc80ce00fcfcd0334ccd0f34032
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1326775377
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3030ccc330ccc3c33f000c3030ccc300c
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c4ff1ffc40f1f0c4f31fcc4cf1
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe3ccbf3200c8c32f0c83f2
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ffff8c0ff03ff0f
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3886775377
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032f00c830320c33400f1cc034c032fc0c730313c0c7c00c000c0c00c00c303331
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f3c03ff00f033f8f0fefc3fb300f0c3f8c0fef03f8c0f2fc0c80c3200fcb30fe
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 14126775377
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0fe30fc0323334fcd0fc8f310c30c31f3c0030f0c3f30ffc00f1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 235575397
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300ff0fe00ff830fe3c0fbf03e3c3f803320c337f032003c4003000c33f0310c3c403f2
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 555575397
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xea20e0a378800058e8de20000e0af1580003825de20000e080000065382000e37532840000003281000e000dc562b3800028100000000600000006ea1cbc4e0000a06f1680039b9
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8dd48e60000375100ef1b80038ce5de201ceeda3788073bb605e201b9b4a3788005b9e0000ea66e781788005b9ebc6e000225af158005b9e5de20016e781788073bb6
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386793859222) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ba801b80018000), (unpackWindows 8 3 5 0xbc6f15dc00bc6f15de20bc6f158000), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386793859222) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 840375397
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc037f3103c7cf13cc030c00c0c300cc3c31
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc8cce3f38c3203370cd3334f32
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 843575397
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f10c0c400f1c03c4c30c000c0030cc0c33c30c
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f23cccbf33200fc833320c33730cd000cb3332
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ce3033bc0ce0cf3800cef0fc8000ec003b00ce
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc330f0cf3c333f0cccc33fcf380c33c30cfcc33
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 853175397
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333338fce3cc8fcd30c83f2ffc40f1f3c7c3100c030cfcc4ccd
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 856375397
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f38f323f34c320fc830df3c7ff1fcc40300c33c3103c4ccd
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 859575397
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4ccd33c7cf13fc4f31fcc4c3100c030cf0c40f1
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce00cc0ce33383ce3cc83f200c8c320cc830e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 875575397
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80c333c3f803f2fc0fbf0fefc0c8f0f10c337f031000c0030c003c43332
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 888375397
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c3100c03300c33f31
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfe3ff8f320f34fcd30c83f2
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 891575397
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fe3ff83f230c8f3233f8ccdf3c7ff1fcc40300c33c3103c4fcd
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 3457975397
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f0cfc33c0c00c000c303030c
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c370f10cc733103c4c0d
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff2ffcbcf2f3340f233c83f2
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 8577975397
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c4ccd0fcbc0c00c000c303030c
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 9857975397
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd0034c0df03430c00c4c0c00c000cf0300f1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf330fc803330cff33
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 14977975397
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10337ccc0c30f0cfc33fcc
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccc0333f37fcd0fc8c33
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3fffcc03f30fcf3f
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 21377975397
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803333340f10fc4fcd3f30cccf33030c00c00f00333fcc
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 22657975397
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80cd3337ccd3c33f0c00c03300c300f1
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00fcc3ff0fff3330cfc333ccfcf3
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1294775477
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f037f3cf0c40f10cf333c00c0c3cf0f0f3c
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03cff2ffc8ccef3c83f2f337c3233cb3f2
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 3854775477
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc3c7c3103c7c0dfcf333c3cf3c3c00c0c3c0cf0c31
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03ccce033b0cef33b3f23fcbcf2f0c8cf20fcbff2
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 14094775477
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3c00cf33c3cfc0f03c3c3f0f0303ccc0f0f330000c33030fccc0f03c
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc37f30dff3c4f00dfc037f031003c4f33c0ccf3333cfccf3f0f1
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c8f0f23cccbf3320c3cbfccd3c0cb3ccd0c3343ccd3f337f032
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03ffccff3cf3bf3cef00fc03f23c338fcf20f3cb3cf2ff3cbf0ce
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 16654775477
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdf0c40f1c3c733c3cf3c3c00c0c3c0cf3f3c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fcff2ffc8ccef3c83f230cbc3233cb3f2
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 2590775477
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337c3103c70f10cf0f3c00c0c3cf0f3f3c
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cccef33830f0fc8ff2f0c8cf2f3cbff2
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 3870775477
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d33370f1f0c40f13034f3c0cf333c30f003000f303cf0f3f3c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff33bff2333830fcfcbcf20fcb0f2f0c80f233c8ff2
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 7710775477
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c003c30f033c
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1214tll c1214tlr
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cfce333bcceff38ff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 8990775477
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c00c003c30f033c
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf034f0dfc3400d03c7cf1ffc4c0d
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233cbc323f37fcd30c8f32
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fff3830f3c3fcce3fcbff23338fce
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 14110775477
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3cf000c033033c0ff0
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fcf3c31fcc7cf1
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc8cf2f3cbfcdf3343cd3f37c32
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfceffc8ccef33bfce
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 16670775477
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1f03433c00c0c3cf0f3c31
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce33cbcf20fcbcce
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 20510775477
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf0f033c00c00f030f0f3c
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccd0fc7ff1fcc40f1f3c7c0d
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1218tll c1218tlr
noncomputable def c1218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bff2303bc0ef3c83f2f0cbf3233c8ff2
noncomputable def c1218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f333bcce3f38c3f
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218trl.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218trr.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21790775477
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337f0d0337ff103c7cf1f037c313cf3f3cf0f00300cc0c3c0cf3f31
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff38ff2f3c83f2fcc8fcdff37c3233cbff2
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 1326775477
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c3030c0f3c3c
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3334cf1f0c40f1c3c7cf1
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1220tll c1220tlr
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cffe0ffb3fefff8cfe3fcbff20fcbc3233cbcf2cfcbcfe
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
