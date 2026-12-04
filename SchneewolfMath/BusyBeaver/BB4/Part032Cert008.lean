import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c1130M : Machine 4 := unpackMachine4 4981587207
noncomputable def c1130tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x210066968e6c706afa39b1c1abf1de098007c77a1625cc04686800000008025cc046858007095a1616968e6c70
noncomputable def c1130tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xadae6cd6f636b7835bdadade0d6f636b9b35bd95e0094cb475b9b359500008d3c740015a0f1d000de83c76f9b9b3595
noncomputable def c1130tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 160524554013) c1130tlll c1130tllr
noncomputable def c1130tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7b35ad6b358001126cda000449875800953600034f1c0800283c7029a5468c7365600007020000841c0a578000b0a
noncomputable def c1130tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x5a5253cde87aecd6b6a8ebb35adaabaecd6b6a8eb835adaabae0d6b6a9a524fcd8af8e0d6b6a1eb835adaaf8ecd6b6a
noncomputable def c1130tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96982004578) c1130tlrl c1130tlrr
noncomputable def c1130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 96990802381) c1130tll c1130tlr
noncomputable def c1130trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe6c7796887582565a2be6095968875b1de5a26afb358e687580465a2adac77be0875a8c7796be6a31de5af980465a2
noncomputable def c1130trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7002344ef737a39c6607000240de2c00090395c568e71af715a39c6adaa39beca5711a39c6bdc468e71a5737a39c6
noncomputable def c1130trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152111574962) c1130trll c1130trlr
noncomputable def c1130trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x8ebde06b5e5cc025a4f5a5002795e694009e57007de858fd69400184700708d58fc01d1a163f00756858fe694001847
noncomputable def c1130trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6afde89b9dabe8c5cdf6af4689b9dabd5a26e7aebe6c6b5d6968c5cdfbe3e6c6b5c7af9b1ad78ebe6c6b5e6968c5cdf
noncomputable def c1130trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187627477719) c1130trrl c1130trrr
noncomputable def c1130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 162336495167) c1130trl c1130trr
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 165701546874) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xa39c77a31e6cde8568468de009501108d009002000), (unpackWindows 16 2 6 0x9736afaeb8eb1ebbe69a55a5be395eada8da9581d6007000), c1130t⟩
theorem c1130tlll_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tlll.values = true := by
  decide +kernel
theorem c1130tllr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tllr.values = true := by
  decide +kernel
theorem c1130tll_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 160524554013) c1130tlll c1130tllr (by decide +kernel) c1130tlll_closed c1130tllr_closed
theorem c1130tlrl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tlrl.values = true := by
  decide +kernel
theorem c1130tlrr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tlrr.values = true := by
  decide +kernel
theorem c1130tlr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96982004578) c1130tlrl c1130tlrr (by decide +kernel) c1130tlrl_closed c1130tlrr_closed
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 96990802381) c1130tll c1130tlr (by decide +kernel) c1130tll_closed c1130tlr_closed
theorem c1130trll_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trll.values = true := by
  decide +kernel
theorem c1130trlr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trlr.values = true := by
  decide +kernel
theorem c1130trl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152111574962) c1130trll c1130trlr (by decide +kernel) c1130trll_closed c1130trlr_closed
theorem c1130trrl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trrl.values = true := by
  decide +kernel
theorem c1130trrr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trrr.values = true := by
  decide +kernel
theorem c1130trr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187627477719) c1130trrl c1130trrr (by decide +kernel) c1130trrl_closed c1130trrr_closed
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 162336495167) c1130trl c1130trr (by decide +kernel) c1130trl_closed c1130trr_closed
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 165701546874) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 6229587207
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfce0fcc803f2000c833fd0fff4333233f04c0c1333040001000000f000300400fd
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf33c3c30cf3003f0ff33ffcccc0fc0fccf0f33f3cc3c330c0cf0c33c3cccf3f3
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 6261587207
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc83f32000c833fd0fff40c32003f4c0c133f040001000000fc003c040cfd
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3003f0ff33ffcccf0fc0fccf0f33f3cc303303ffb00330fcccf3f3
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 15170387267
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc0cc30fffcfc803f23cfc83033000c800fdf03f7f00c00000f00c00007c032
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 15170387327
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc8c33f030001000000c30300fd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 15170387527
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc3f20c040fd00c8c33
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 15170387587
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f230cc0fd0003c3c0004032
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 17733587207
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333fcc0e0fc800ef03bc0103f400100030003004032
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 15237443587
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0ce30cc0f30004032000003cf0f03f2
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 15247171207
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ccc03f033833d00c8c330c04cc00004f000000c00030003d
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 2463043207
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c013c070c00003000cc00001
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303cc3300380ce00cc333
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 3743043207
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c80ce0cc803230c8f320f040c1c3070010000001cc073c1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0fffcfcf33fccc0ffccc3333cccc330f38fcef0cccf3
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 8863043467
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f380f20338cce00c8c32000003c0004f32
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fffccc0f0c3ff33f0cc3333ccfcf3
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 15263051207
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf013037cc00004c01cc03f000003000f0030c0
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3333cccc3f033803300c80f20038c33
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 15263059207
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc00004cc00003c00fc03cc0
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320c34f0d00cb3c103070c10f04c0d
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f38c33f0cccce3cc80f203383ce
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfcff3fccccf3f3cfff3
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 15263067207
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c800320cc37330d300c800010c034f0c000000f0003f303300d
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff333f0cccf3333cc0fc3033cc0cc0cce00338c0ce333380333
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 15263099207
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330fcc3303c80ce0cccf0d0034c0df300000f003f000004032
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 15263107207
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c0d3c37cc00003c00fc00001
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcc3300380ce00cc333
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 15263115207
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340010034c0d3c03f000000c00f003cc0
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc03f30fcc3303c80ce00cc333
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 15263131207
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3cccc3f30cc0f203383333cf400130f7f000003c00f300032
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 15263139207
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3dfc07c013c07cc10007f00f303c000000c003c00c01
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3330cc33300fcf0e033800e00c80f23038033
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 15263147207
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcbf0320ccf4f33dfccf400013c0f4f0c000003f000fc303f03d
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f00ccff03f0ccfff0ce0c0cc00cefc3c80cf23c33bf033
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 15263155207
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c80ce3cf4c3d0cf4032ff03cc03f03f000003c003300001
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3fffcfcf33fccc3ffccc3333cccc330f38fcef0cccf3
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 15263179207
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd00c83c130f4f3df303fc00003c00fc00001
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f30cc33303c80ce0f38f33
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 15263187207
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3cccc3f30cc0f203383333cf400130f7f000003c00f300032
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 16543043207
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bcc100c80f2f004f0100000013007f01
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ccc03f30fcc333c380ce00cc333
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1189587427
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f80010003c0030f0c3d
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 1189587447
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03230f80fe0007c010003c0030f0c3d
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 2469443587
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x40320ff33fc3ff00fcc3f303c000003c30f0cfc
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cff3033cccf03cccf303f83fe30cc3f3
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 2491843247
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8c032f00c803f200007000100000c00cf00300032
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cfcc0cc30cf3c33fc0fefcfc800fe303f83033
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 2491843447
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0c0ccf00f0c0f803f2300f800fe000cb30013c004c03c00003c0000000430f2
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 3771891207
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f203f8c33003700d0000c000004032
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 3771931207
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00fc800fe0c0ccc03d000033000000040032
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 3771971207
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccccf03f80320fc8c330cf4301c0f4cc000000c0000733d
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 15291843227
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03f20c0f800fe00004f00100003c0003c0300032
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 15291843267
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffcc0cc30fff03fbf3f2003f8303300fc80032f00cbf00c00000f00c00004f3f2
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 15291843327
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203f8c33f030001000000c3030032
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 15291843367
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe30cc0320003c0c00043f2
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 15291843467
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00cbc320fcbffc0003c3cf3f0001
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cfc3333fcffe33fbcfe0ffbffe
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 15291843487
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3ab72d9e40000000880407a816d9e4acea05b679007ab72d9e401ea000aef007a812d9e400000000402b3a8000ba4acea0002eb2b3a812d9e4
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf59812dcd69d6604b735ab3aa5b96ce01eb96e5b3ab3ae5b96ce0000b6e627800065b989e000027c4e0800037313820000013e27807aa5b96ce
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27598009ab73d66002eadcf5b800058b000e0009e4cf598009ab7acea0025b7807a800b6de000edcb7358f59b72dcd69d66dcb735a75b8000483
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf96e6b1c003804fac7000e96e6b1c003adb9ac79d66b6e6adcf59e5b9ab73d6696e6ade759a5b9ab73d66b6e6ade759e5b9ab7
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084613815) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941022422) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x196e56dca5b9009edcb40b6812d001600240010000), (unpackWindows 6 3 5 0x2b3a80f59d667acc0038000), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084613815) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941022422) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 15291843527
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3333fc0fe0c040320fc8c33
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 15291843567
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ff8c330fc800100cbcfc0003c3cfff00fe
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 15291843587
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fe30cc0320003c3c00043f2
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 16571851207
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03f20c0f800fe3c004f00d00003c000000040032
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 16571931207
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203f8c3330f7c3d0003c000004032
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 3775091207
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700dcc340010000c003c0000d
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cc3300c83f203f8f33
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 3775171207
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d0c0703d0cf4fc000000c03300001
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ccc3f3333c0fecff40320fc8c33
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 8895043467
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4f3cfcf3c3c000030030f033c
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8ff2ffcbcf2f0cbf3233c83f2
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc33f3f8ffefffbc33
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 15295043227
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f33fcc0f30cccf3333cc0330c0cf03000c0003000c0330cc
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0f8ff20fcb3f2ffcb03230cbc01c004c0100cbc32
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccc333ffbffef0cfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 15295043267
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ff30001c007ccc0003c0c3330fcc
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffcb03e03fb3f230cbc320fc8ff2
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccffef3f83fecffbffe
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 15295043327
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33f0cf333c0c000000c3030f0c
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcc3300c83f203f8f33
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 15295043367
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbfcc00040323c33f0c0000c0cf033ccc
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f303fccff30ccf3330f8f3e03f80f3
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 15295043467
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f800100cbc32f3f0ffc0003c3c33f3ffc
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30cfc3333fbcfefff83f3
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 15295043527
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ccc3f333fc0fe0c040320fc8c33
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 15295043567
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff000100cbcfc0003c3c33f0ffc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3333f83fe3ff83f3
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 15295043587
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f8c330fcc00100cbcfc0003c3cfff03f2
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 2498371427
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf330cf430100f40320cf0cc000f0f000000c000300001
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 2498379427
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c100040c13ff3cfc0ff3ffc03f0c3cf0f3c000000c0000f0cfc
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fcc0cf30cc0320cc8cf33ff7cfd0ff40fd30f7c3d33f7ffd
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 2549443447
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3300f8cc100c833e0c04001300403c00000c00cf0f01
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 2555843447
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0f200f8c330004c01000300000f0032
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 2517443567
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0f20038c330004c01000300000f0032
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 2520643567
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0f20038c330004c01000300000f0032
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 2549443567
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0100f033c00040c00003000cc030c0
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cccc0f3c3c03e3c0403203c8c33
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 3829539207
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3300f833d00c833e33043013c0400100000c0300403d
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 5093571207
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3300f833d00c833e0c04cc00004f000000c00030003d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 5093587207
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c8c32f0c803dc0f40010000c00c004032
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f033f0cf30cfc33f3c803ec0f8c0f
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15317443227
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc00100030003030c01
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15320643227
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30cc00100030003030c01
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15327043227
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff00ccc3303ccc0100c8c0c0003000000400e
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 15349443227
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc333ccc0320c04f0100f80013030f0c0300000c003300c300c01
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 15298251287
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c800dc0370320004cccf330c0c0000c00f033001
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15298291287
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff300fc00ff0c0cc0032300cc30f30003430cc0000730000000030000c030c00d
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 15298307287
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c800dc0370320004cccf330c0c0000c00f033001
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 15298371287
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc333cc00c033300ccc3000cc00000330000c3003cc0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4000100c04c03dcf33033cc0c33330cc0f33333cc
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc30f3cc3ccccf30c0cc3333000c80c32300ccc0f3
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff303fc0cff300fcc33f003fcccff
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 15298291427
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303fc00d303403200f0c3c0000c00f000001
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 15298299427
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303403230cc0010003c0030f000d
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 15298371427
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f403230cc0fc0003c0030f0001
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 15298379427
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00010f04cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30cccf33fcfffd00c83fd33f7cfd3ff4332
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 15317443447
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303fc0320038c0e0004c01000003c30f3c01
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 15359043447
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30cfc010000c3c0004032
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 15355843567
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe33f83fe30cc3f20004032f3f000030f3c3cfff00fe
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 16591051207
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff00ccc3303ccc0d00c80010003000300400e
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 16597451207
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c800e30ccc0100030000004c0d
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 16607051207
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff00ccc3303ccc0d00c80010003000300400e
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 16629451207
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc333ccc0323034f0d00f83010004c010300000c003300c300f01
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 16635851207
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x323c004300d3c034000100000c000f00003001
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc303f003fc00fe00fc8003e0c0f83033
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 16639051207
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc03e30cc0f33004c0d00030000004032
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 16597475207
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e0c03430cd000cb300100000300000004000d
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff03fccc03f003fc30f3300cc3033003cc03f3
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 16629475207
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e00c3430cd000cb30010000030c000004300d
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc03f003fc03f30c0cc00f30c3cc0ff3
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 16578371427
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f403230cc0fc0003c0030f0001
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 17877443567
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c000030000f3c3c
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef0380f200cbc32fccbcf2
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1220tll c1220tlr
noncomputable def c1220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc330338ccef33bc33
noncomputable def c1220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c1220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1220trl c1220trr
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220trl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trl.values = true := by
  decide +kernel
theorem c1220trr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trr.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1220trl c1220trr (by decide +kernel) c1220trl_closed c1220trr_closed
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 17893515207
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00c8c32f0c8c0d0003c000007c0d
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cfc3300ffc3f
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 17893595207
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30ccc3d0003c000004032
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 17909443567
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f830100c83f233f0ffc00003c003f0001
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcf3303fccff0ffbffe3cfbf3ef3f8c33
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 24293443227
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c0c8c32f0c8001c004ccc000300cf330032
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3303ff0ff3ffbffeffc83fecff8c33
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
