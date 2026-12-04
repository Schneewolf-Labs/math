import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2101M : Machine 4 := unpackMachine4 11649836677
noncomputable def c2101tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x69f59d59d304cb85675674c152e100359d3001a7c00d674c132e100359d300087d675674c132d500000b0c54b5400002c3152c7000003000000000000c0052c7000003000001400002c30021f00359d30
noncomputable def c2101tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1a4c00d62dd132d500358b7401a7d831874c132e160c61d3054b85831874c0069f58c61d304cb85631874c132e161d59d300087d875674c0069f61d59d3054b85875674c152e158c61d30
noncomputable def c2101tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372602805001520) c2101tlll c2101tllr
noncomputable def c2101tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x152d560c60b740000000031404069360c60b744cb5563182dd152d558c60b744cb5583182dd132d561d58b7454b5587562dd152d559d58b7401a4d67562dd132d559d58b7401a4d87562dd0069358c60b74
noncomputable def c2101tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x68359d39f4000875674e7d00069d58c7d04001a31831f4100020359d39f400080d631f4100068358c7d04001a756753392d52c00035874001a0d67533900068c61d4ce4000875631f41
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1421634229789) c2101tlrl c2101tlrr
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372549761731444) c2101tll c2101tlr
noncomputable def c2101trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a4cb0d67555a2d52c359d5569a4cb0000d55a0052c00001c08b54b000007022d52c00035568b54b756756856932cc61d5a14b54b0d67568500068c61d39f5a4cb0d6756856932dd59d5a14b54b31875685
noncomputable def c2101trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x358c405c000059d39a236932cc60c8588b54b31832162000016310200cb54b0d6321626932dd58c8588b54b3187555a2d52dd59d5569a4cb3187555a6932c358c8588b54b75632162
noncomputable def c2101trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 462668731733338) c2101trll c2101trlr
noncomputable def c2101trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x69360c60c2f4cb55831830bd32d558c60c2f54b55875630bc069358c60c2f54b55631830bd52d559d58c2f01a4d875630bc069359d58c2f4cb5400d630bd52d500358c2f4cb55675630bd32d561d58c2f
noncomputable def c2101trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1631069ac000060c41a6b2d52cc60c615c000059d39a6b00001874e69ada4cb756318572d52dd58c615da4cb0d63185700069d58c413c001a3183104f2d52c358c615da4cb31831857
noncomputable def c2101trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372551381814319) c2101trrl c2101trrr
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21478345775) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 113638854269) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xc61d75674359d60c61631861d59675600358c60c75630358c0000c0000), (unpackWindows 10 3 6 0x6952d54cb5406932d52da4cb0052c0008000140000), c2101t⟩
theorem c2101tlll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlll.values = true := by
  decide +kernel
theorem c2101tllr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tllr.values = true := by
  decide +kernel
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372602805001520) c2101tlll c2101tllr (by decide +kernel) c2101tlll_closed c2101tllr_closed
theorem c2101tlrl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlrl.values = true := by
  decide +kernel
theorem c2101tlrr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlrr.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1421634229789) c2101tlrl c2101tlrr (by decide +kernel) c2101tlrl_closed c2101tlrr_closed
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372549761731444) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trll.values = true := by
  decide +kernel
theorem c2101trlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trlr.values = true := by
  decide +kernel
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 462668731733338) c2101trll c2101trlr (by decide +kernel) c2101trll_closed c2101trlr_closed
theorem c2101trrl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trrl.values = true := by
  decide +kernel
theorem c2101trrr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trrr.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372551381814319) c2101trrl c2101trrr (by decide +kernel) c2101trrl_closed c2101trrr_closed
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21478345775) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 113638854269) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 11713836677
noncomputable def c2102tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22bdcb32cb005b72ccb2c22bd8072cb005b601cb2c008dcb32cb0000a00016322b8800058c00000000600ab380001808ace000060008d8072cb0
noncomputable def c2102tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x168cb325e48ae34cc97922b880725e405a201c97922b8cb325e405b726532c22bdd194cb08af74ccb2c016dd332cb08af726532c016dd194cb0
noncomputable def c2102tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38070856880) c2102tlll c2102tllr
noncomputable def c2102tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17158e5996db45639665b5715800391db456000e4740040e5996d05a3465179000000032818ae32651790168c9945e48ae34651790055800391d
noncomputable def c2102tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x40e4cdba001199336e800b329996d01560000e097158000382002d99665b5715b29996d001199665b5715e65996db45799665b6d15b29996d
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2967837037) c2102tlrl c2102tlrr
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96858220004) c2102tll c2102tlr
noncomputable def c2102trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb32998ca5c56393374800b66598ca5c56ca6632ad15b2998ca002c3966329715e6598cab456000e3297158e598cab456396632ad15e6598ca
noncomputable def c2102trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b32b23000a01c98bc00b328cdd20001263900c0000e4c717002d9933749715b28cdd2002c3933749715e64cdd2b457993374ad15b28cdd2
noncomputable def c2102trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098162810322) c2102trll c2102trlr
noncomputable def c2102trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17158e4ca47b456393291c168c99462f8ae346518bc168d19462f8ae34cc98bc168d33262f05a201c98be2b8cb3262f05a32cc98be2b8c99462f
noncomputable def c2102trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14652d6c0004b32b5b00014ccad6c0004994b5b5c56ca3291ed15b28ca475c57993291ed15e64ca47002d993291c00b328ca47
noncomputable def c2102trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2967784007) c2102trrl c2102trrr
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385989019183) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319341770) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3299ccb239668ca4994a6652cc8039328ccc9839300018000), (unpackWindows 9 3 5 0x1605a315c6d15ae2b015600200028000), c2102t⟩
theorem c2102tlll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlll.values = true := by
  decide +kernel
theorem c2102tllr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tllr.values = true := by
  decide +kernel
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38070856880) c2102tlll c2102tllr (by decide +kernel) c2102tlll_closed c2102tllr_closed
theorem c2102tlrl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlrl.values = true := by
  decide +kernel
theorem c2102tlrr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlrr.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2967837037) c2102tlrl c2102tlrr (by decide +kernel) c2102tlrl_closed c2102tlrr_closed
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96858220004) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trll.values = true := by
  decide +kernel
theorem c2102trlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trlr.values = true := by
  decide +kernel
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098162810322) c2102trll c2102trlr (by decide +kernel) c2102trll_closed c2102trlr_closed
theorem c2102trrl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trrl.values = true := by
  decide +kernel
theorem c2102trrr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trrr.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2967784007) c2102trrl c2102trrr (by decide +kernel) c2102trrl_closed c2102trrr_closed
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385989019183) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319341770) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 11905836677
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cff320000c0c0f3c0c8fc323f334f3cd3ff34f332
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 12033836677
noncomputable def c2104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c2104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0c0f0cc3c00033ccc8ff3200c0c0c32000c8f0323cf34f0cd03334fccd3ff34fc32
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2104t⟩
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  decide +kernel
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 12289836677
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c4303c0f0f03031fcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3433cd3cf343fcd3c3343ccd0fcc400f10c334fccd
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f000cc0c333f0c8f3323fcc80c0f
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 12353836677
noncomputable def c2106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334303c0f0f000f1fcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2106tll c2106tlr
noncomputable def c2106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f000cc0c333ccc83f323fcc80c0f
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2106t⟩
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  decide +kernel
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  decide +kernel
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  decide +kernel
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 12609836677
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cff32000cc0c0f3c0c8fc323f334f3cd3ff34f332
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 12673836677
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f003c800330303cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 14465836677
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc0303c0ffc0f3f0fcfc0fff03f3c3ff303c3c00c30000c3f030ff0c033f0
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03c0cfc323fcc8333f3ff340fcd0ff34fccd003c4f0cd0cf34f032
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 14593836677
noncomputable def c2110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c433f00ffc0303c0fcc0f0f0000c3f0300ccc0fcf0
noncomputable def c2110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00c0c0f030ccfcf0320333433cd03f340c32
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2110t⟩
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  decide +kernel
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 15297836677
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0ffc0303c003c4fcf0000c3f0303c3c033f0
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0ff30ccfc0cf303f34f03203ccc03f3
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 15361836677
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc323337ccd0cfc0f133c4c3c00c3c30f0f3cf1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 16641836677
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf2f0c8cf20cfc0f13334c3c00c3c30f0f3ccd
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 17985836677
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3f0c8cc30cffccdc3c4ccd30f0030f0c303c03c4c32
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 18049836677
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc33703103c7c3000c0c3030f30f1
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff30c33fccfcf03fc0c303300fc03cc0ccc3
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 18305836677
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc3f0c8cf2f3cbcc3
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 18625836677
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f0c8cf30cfc0f13334c3c00c3c30f0f3ccd
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 18689836677
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 20485036677
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f1ff3f000f10f3f3f0fc033f0fcfcfc0f3c0f00c0f3f030000c3c030303c0f0fc
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffcc38330e3cc38333ffc0cbf0cd3c0cbf3f10cfc4f3f13c337f00e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 2) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 20488236677
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0cc38f0cd3c0cb330e003c40cfc333f0303c000c3f030cc0f0c0f1
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 2) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 20491436677
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff333f0cc38f032303cb330e003c40cfc333f0303c000c3f030cc0f0f0cd
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 20501036677
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f00f000c3c30fcc3cf0
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff23ccbf32f3c8c32f334fcdff37c32
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffccef038f0efc3bfce
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 20510636677
noncomputable def c2123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c2123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c2123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2123tll c2123tlr
noncomputable def c2123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0effc8c0ef03bf323f37fcdf0cbcf2
noncomputable def c2123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff33bfce00ffc3f
noncomputable def c2123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2123trl c2123trr
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tll_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tll.values = true := by
  decide +kernel
theorem c2123tlr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tlr.values = true := by
  decide +kernel
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2123tll c2123tlr (by decide +kernel) c2123tll_closed c2123tlr_closed
theorem c2123trl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trl.values = true := by
  decide +kernel
theorem c2123trr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trr.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2123trl c2123trr (by decide +kernel) c2123trl_closed c2123trr_closed
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 20517036677
noncomputable def c2124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2124tll c2124tlr
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3ef3cbff2f0cbccd3f37fcdfccbc3e
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tll.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tlr.values = true := by
  decide +kernel
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 20520236677
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 20523436677
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2126tll c2126tlr
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3ef3cbff2f0cbccd3f37fcdfccbc3e
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 20533036677
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2127tll c2127tlr
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3ef3cbff2f0cbccd3f37fcdfccbc3e
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 20539436677
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13334ffc03f0cfcf3f3ffc
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2ff37c32fcc83f2
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe03f8cfef3f8ffe
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 20542636677
noncomputable def c2129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f13337ccd3ff3ffc33f3cfc0ff00f1
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2129tll c2129tlr
noncomputable def c2129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8f3efcf8cfeffc8c3ef0cbf32f3cbc3e
noncomputable def c2129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fffff833f3cfccff
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tll.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tlr.values = true := by
  decide +kernel
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129trl.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129trr.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 21889836677
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343ccd033c4f0cdfc334333cfccf0303c000c3f030fc0f000f1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f00c0c033f0ccfff0f23f3cbf032ff334f0323c3cbfcf2
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 21953836677
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd3f337f0cd033c4f0cd03334333cfccf0303c000c3f030fc0f000f1
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc033fff3c803030ccfff0f2033c800f23c0cbf0323c3c8fcf2
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 22017836677
noncomputable def c2132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd03334f0cdfc3343ccd003c4333cfccf0303c000c3f030fc0f00cf1
noncomputable def c2132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc033f0330c003f0ccfffcf200c0ff0f2fc0c8f0f23f3c800c3
noncomputable def c2132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2132tl c2132tr
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2132t⟩
theorem c2132tl_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tl.values = true := by
  decide +kernel
theorem c2132tr_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132tr.values = true := by
  decide +kernel
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2132tl c2132tr (by decide +kernel) c2132tl_closed c2132tr_closed
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 22145836677
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3ccc8ff3200c0cffcd3c0c8fccd3c3340ccd3cf34fc32
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 2) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 22209836677
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030ccfcf0cd03334f0320c0f00c31000c3f0300ccc000f1
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 22273836677
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030ccfc0ccd3c0c80c320c0f000f1000c3f0300ccc0f0cd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 22337836677
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c334303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f0000c0c0300c0cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 2) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 22465836677
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc033303ccc0fcd0333403cd3c0c800f10ffc0303c0f3c00030fc0c030f00cfc0f0cd
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 2) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 22529836677
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd033c400f10c3c43cf13ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfffcf200ccc333ffc3cbf0323c3cbfccd0f334fccd3c0c8fcf2
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 2) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 22593836677
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33343ccd3c33400f1033c7f0cd3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfffcf200ccc333f0f3c8f0f2fc3cbf032ff334f0320c3c8fcf2
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 2) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 22657836677
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfc33430cd3c3340ccd003c4333cfccf0303c000c3f030fc0f00cf1
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfc3cf33c0fc333f00cccfcf2ff3c8f0f23c0cbf032fc3c830f3
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 22849836677
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343ccd033c4f0cdfc334333cfccf0303c000c3f030fc0f000f1
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f00ccc033f0ccfff0f23f3cbf032ff334f0323c3cbfcf2
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 2) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 22913836677
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd3f337f0cd033c4f0cd03334333cfccf0303c000c3f030fc0f000f1
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f00ccc033f0ccfc0cf23f3c8f0f23c0cbf032fc3cbfcf2
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 2) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 22977836677
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc333f00ccc0cf300fccf0cd03334303c000c3f030003c4f032
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 2) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 23045036677
noncomputable def c2144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3cf0f003ccfc3ff0c0f3f30c3c3c3000c3030ccc3cf0
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc4cf103c70f1f3c7cfccff3f3cccf0f3cc3f3ffc
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2144tll c2144tlr
noncomputable def c2144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf203cb0f2f3cbc323ccbfcdf334fcd30cbf32
noncomputable def c2144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3f3bfceccff0ce333bf0ef038f0e033bcce
noncomputable def c2144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2144trl c2144trr
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2144t⟩
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tll.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tlr.values = true := by
  decide +kernel
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144trl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trl.values = true := by
  decide +kernel
theorem c2144trr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144trr.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2144trl c2144trr (by decide +kernel) c2144trl_closed c2144trr_closed
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 23051436677
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc00f200c380cce003c4f0cd000c3f0300c0f0f032
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 2) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 23054636677
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f23c0c8f0cdfc337f032fccf0333c3ccf0303c000c3f030fc0f000f1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccffc33f00cfcc33f0ccfc3cce3f33bfcf20f3c8fcf20333bfcce
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 23061036677
noncomputable def c2147tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c2147tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00f1
noncomputable def c2147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2147tll c2147tlr
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcce0338cceff3bc0e3fcbff233cbc32fcc80f2f3cbf0e
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147tll_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tll.values = true := by
  decide +kernel
theorem c2147tlr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tlr.values = true := by
  decide +kernel
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2147tll c2147tlr (by decide +kernel) c2147tll_closed c2147tlr_closed
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 23077036677
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00f1f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffff8cfef3f833ffcfbff2f0f80f2f0cbf32f3c80fe
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 23080236677
noncomputable def c2149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37cf1f0c7f3103c7ff1
noncomputable def c2149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2149tll c2149tlr
noncomputable def c2149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbcf2ffcbc3ef0cbf32f334fcdff340f2
noncomputable def c2149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33fbcfefff8c3f
noncomputable def c2149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2149trl c2149trr
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149tll_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tll.values = true := by
  decide +kernel
theorem c2149tlr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tlr.values = true := by
  decide +kernel
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2149tll c2149tlr (by decide +kernel) c2149tll_closed c2149tlr_closed
theorem c2149trl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149trl.values = true := by
  decide +kernel
theorem c2149trr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149trr.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2149trl c2149trr (by decide +kernel) c2149trl_closed c2149trr_closed
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 23083436677
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33fbffe3cf8c3ef0fbcf2fcc80f2ffcbf3e
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 23086636677
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcf032033f800f1000c3f0300c0f0f0cd
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 23093036677
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc33f3cfc0ff3ffc
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2152tll c2152tlr
noncomputable def c2152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf2ffcbf323f37fcdf0c80f2
noncomputable def c2152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c2152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2152trl c2152trr
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152trl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trl.values = true := by
  decide +kernel
theorem c2152trr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152trr.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2152trl c2152trr (by decide +kernel) c2152trl_closed c2152trr_closed
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 23099436677
noncomputable def c2153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc33f3cfc3ff00f1
noncomputable def c2153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2153tll c2153tlr
noncomputable def c2153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2f0cbf3203c83f2
noncomputable def c2153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe33fbcfe0ffbffe
noncomputable def c2153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2153trl c2153trr
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tll_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tll.values = true := by
  decide +kernel
theorem c2153tlr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tlr.values = true := by
  decide +kernel
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2153tll c2153tlr (by decide +kernel) c2153tll_closed c2153tlr_closed
theorem c2153trl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153trl.values = true := by
  decide +kernel
theorem c2153trr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153trr.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2153trl c2153trr (by decide +kernel) c2153trl_closed c2153trr_closed
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 24833836677
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0ffc0303c003c43f30000c3f0300ccc033f0
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03c0c03c30ccfc0f3203f34f032030c80303
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 25089836677
noncomputable def c2155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334330d0fc34300d0c0f03c3c003c43c0d
noncomputable def c2155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2155tll c2155tlr
noncomputable def c2155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc8fc323ccc8ffcd0f334fccd3cf34f032
noncomputable def c2155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f0fcfc0c3f033cc03f3000fc033f
noncomputable def c2155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2155trl c2155trr
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2155t⟩
theorem c2155tll_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tll.values = true := by
  decide +kernel
theorem c2155tlr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tlr.values = true := by
  decide +kernel
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2155tll c2155tlr (by decide +kernel) c2155tll_closed c2155tlr_closed
theorem c2155trl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trl.values = true := by
  decide +kernel
theorem c2155trr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155trr.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2155trl c2155trr (by decide +kernel) c2155trl_closed c2155trr_closed
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 10270668677
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03c300e000c8f032fc03800f1003f7f030000c030300c0f0f0fd
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 23070668677
noncomputable def c2157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b2accd43e6ecab3352f9b800acc43e6ea8b3352f9baa2ccd4000a0001230003aa2ccbc00000000600a938000180be6e0000600f9b800acc4
noncomputable def c2157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf20002ea8a99800050ebe660001438002815162601520000e08000458f3820000000ca04054800399dcdf2000e7740005595382
noncomputable def c2157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271610256596) c2157tll c2157tlr
noncomputable def c2157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6f165599af9b8151666000f1655998f9bc59566601f35656ecb37cd595bb2cdf20546ec807cc595bb2cdf31656ec8f9b8151666
noncomputable def c2157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2cab2b7c07caa2cadfcdf2a8b2b7c07cb2acadf0000cab2a7c054800a8cf3e6f565599af9bd5956660000a8b1e5f37c800a8cf
noncomputable def c2157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029264998) c2157trl c2157trr
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33421597618) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156562ca81516558a8b00050000), (unpackWindows 8 3 5 0xcdf203e6f9b9f370152001c0028000), c2157t⟩
theorem c2157tll_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tll.values = true := by
  decide +kernel
theorem c2157tlr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tlr.values = true := by
  decide +kernel
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271610256596) c2157tll c2157tlr (by decide +kernel) c2157tll_closed c2157tlr_closed
theorem c2157trl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trl.values = true := by
  decide +kernel
theorem c2157trr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trr.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029264998) c2157trl c2157trr (by decide +kernel) c2157trl_closed c2157trr_closed
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33421597618) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 10302668677
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4f032003c4f0fd00ff433f00ffc030f0000c3f0300f3c0303c
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c3ffe3c33c0ccf0c3f83cfe03ccbf03e0ccf833fe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 2) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 12033876677
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000c032f0c800f33f40f103f7c3000c0c3030f3cfd
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 12673876677
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8033003ccfdf3f4c3c00c3c3003c7c32
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 24449876677
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff40f100c3c3030f00fd
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 24833876677
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c4cfdf3f4ff000c3c3033c0c3c
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0cc83c3f0ffcff
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 25089876677
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff4cfdf3f4c3c00c3c3003c7c32
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 1294692677
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bccef3f70f133f7c32fff33fc3ff0c3c00c3c300ff00f1
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 2574692677
noncomputable def c2165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30031003c4f3fc0cff333fcfcff303f0f0fc3f030000c0303000fc0303c
noncomputable def c2165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cef003cf0323c3f7f0fd3c33bfff1003f7cff103fc70ff13ffc700fd
noncomputable def c2165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2165tl c2165tr
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2165t⟩
theorem c2165tl_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tl.values = true := by
  decide +kernel
theorem c2165tr_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165tr.values = true := by
  decide +kernel
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 2) c2165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2165tl c2165tr (by decide +kernel) c2165tl_closed c2165tr_closed
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 3854692677
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4f3fc0cff333fcfcff303f0f0fc3f030000c0303000fc0303c
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cef003cf032fc3f700323c33800fdc03f4fff1c3fc7cff1fffc4f0fd
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 2) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 7694692677
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c0f003fc0cff3f030000c030303c0c003f0
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cf0ce3003cf032003f430fd3c3f430ce
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 2) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 8974692677
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bccef3f40f133f7c3230c4ffcfff0c3c00c3c300ff3c31
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 10254692677
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b00ff0cbcfd30c8cce03c4ffcfff0c3c00c3c300ff0cfd
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 15374692677
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33bcfdc3c4cfdf0c8c313ff3ffc0ff0030f0c0c3ccff00f1
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 16654692677
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338c3233f7cfdf0c80f13ff3ffc0ff0030f0c0c3ccff30f1
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
