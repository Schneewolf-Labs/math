import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c1144M : Machine 4 := unpackMachine4 6364948657
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce3f3bccefff4cce0f38cfdf3f7c3df3c7ff1fcf4ffd
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcff3303cf33300cc3333ccf0f3
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3ff0f033f30fc03c30f3c3f0cf
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 7708948657
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcfc3fff00c0f3fc30000c3f030030c3ff30
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3fff433ce0ff38f0fd3f0c4ff31003c4fcfd
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 8989268657
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03c3c0cfd003f4f0fd00f08f031030c43f30000c3f0300c0f000f1
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 8989588657
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc40f310c0f0f031030c43cf00cfc03f30000c3f0300c3c03ff0
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03c3c00cf0333c03c203f0803fd3c3f40cfd03ff433ce
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 8990068657
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4303c3c0c433f0000c3f0300fcc03ff0
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0fc20cf380ffd003c4f0fd033f403c2
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 8990228657
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4fc310c0f03c3c3c0c7ff30fcfc3fc30000c3f0300fcc3fff0
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0f03c0803c20cf38fffd000080cfd003c4f0fd3f3f40c02
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 8990708657
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43cfc3c0c40c310fcc0303c000c3f0300ccc030fc
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3cce0cf38030f033f403f23ccf4ff3d3c3f430ce
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 8991028657
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c33ce00c3c30ce033f403f20f33800f13c0c40c310fcc00030fc0c033300c0f0f0fd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 8991188657
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fcc3ff30fc3c03330000c3f030ff0c3f330
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13f0c4f3313fcc4f031fffc0303c0f0f00c31
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1152tll c1152tlr
noncomputable def c1152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf23cff4fffd003c80cfd030f4033d3c3f4fcfd
noncomputable def c1152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf03c3c3f0f0c33c3c0f0cf383fce0c03c330f
noncomputable def c1152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1152trl c1152trr
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152trl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trl.values = true := by
  decide +kernel
theorem c1152trr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152trr.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1152trl c1152trr (by decide +kernel) c1152trl_closed c1152trr_closed
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 8991508657
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ffc3c0c40c3103fc0303c000c3f0300fcc033fc
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f00fc833ce0ff38f3fd3c3f40cfd3f3f4fffd
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 8991668657
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc833ce033f40ff13c3f4fcfd030c433fc3c0c43f30000c3f0300c0f000f1
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 8991828657
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03c3c03f23c3f40cfd03fc8f031030c43f30000c3f0300c0f000f1
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 10269108657
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x365eccc0aa6e05b3302a9bb16ccc0000c37b3302a9b80039bc00000000600a928000180000a0001232a9bad999bc
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf666a65379800058d0152000de540548000281002a37b139000ae5ec4e4002ac8313900000003281
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 857787584) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2806f6264de6c5b17940003d9030200010640c08154ad997dd055201beec4154b32fbb10552b642ec5379816c5e5
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x552c5b217c000320c857055205b217c0000dec817002ab64189aa9b800b64eaa6eb62d93800065ec857
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2872243750) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68786841) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2d995b20ccbc037b20ccbd837b18b6016c5b16002c0018000), (unpackWindows 6 3 5 0x2a9b8015055202a40028000), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 857787584) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2872243750) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68786841) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 10269268657
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f03f0833ce03ff4f0fd00ff40c0203cc4303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 10269908657
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031fffc0303c0f0f3ff30000c3f030ff0c3f3f0
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0300833ce0ff38fcfd3fcc400f13c3f4fffd
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 10270068657
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc4f0310c0f03ff0fffc03c3c0cfc3fc30ffcc3f030000c030300f0c3f3f0
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380f0f03f080c0200f0833ce03ff4f0fd3f3f400f103cc4ff31003f4fffd
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 10270228657
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c4303c0f0f0f031ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0300833ce0ff38fffd003c4f0fd3f3f40002
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 10270708657
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f43cfc3c0c400f10fcc0303c000c3f0300ccc030fc
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3cce0cf38030f030c803f23fcf4f0fd033f430ce
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 10271028657
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a96382cef2000143b3bc8000382c9ce0000e0b79380003820000f640e0800000032810152000de54002800048c00000000600a92800018001520000a04e738000382
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xde776a5b348fbc800adda01f6395b34b79d8e56cd201f76a5b34b79d8003cca01f6055b348fbc800393ede7600032a807d806fcb2000e37b370b79d8156cd2
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671544870) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfbc8156a6ecef2055a9b8fbcd2d4ddacef32b53768003d2d4ddacef34b5376b3bcaad4dda000f2b53768003aad4dda3ef201cb76b3bc8072dda3ef2ab53768fbccad4dda
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f74b52d9f79dd2d4b6701f601cad9c07daad4b67de76ab52d9c0004ad4b1f00014b52c7f3bcda96a6e000f6a5a9b8fbcda96a6e000037b205f79d800ab67
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954559086) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555293441498) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb52c39580ab52d495a8ab50039006f1bd800280018000), (unpackWindows 11 3 5 0x1bcec07de7793ef202a7793e4e739ce001c0028000), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671544870) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954559086) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555293441498) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 10271508657
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c000f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f4ff3d3c3f4fc3d003c403f13c0f4f33d
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3fce00c3c3cce3fff40c320c33833ce
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 10271668657
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf031fffc0303c0f0f3ff30000c3f030ff0c3f3f0
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f030c833ce0ff38fcfd3fcc400f13c3f4fffd
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 10271828657
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc313fcc4303c0f0f0f031ffcc3f3f0000c3f030ff0c3fff0
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0ff20cf383fce030c800f23c3f4fcfd3fff403f2
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 11612948657
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03f0ffc0c3cfcc00f000c3c300cc3cf0
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4ffcfcf0cfcf3f3ffc
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3bffd333bcce33f7cfdffc7c3dfcf4ffd
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00fff380030c0cc0f
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 11804948657
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3bfce000fcce3ff7ffd33383ce
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c3ff0f033fc0f0f0c00f303c30f
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 11932948657
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f3bffd33f7cfd3ff4cce
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 12124948657
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f3bffd33f7cfd3ff4cce
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 12316948657
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f31fff0c31f0c7f31
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefff4ccef33bcfdf0f7f3d33f4ffd
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00fff380330cccc0f
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 12444948657
noncomputable def c1171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffdffc7c3dfcc40f1f3c7f3d
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1171tll c1171tlr
noncomputable def c1171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333cfc330cccf33ff38033f3383ce3f38c33
noncomputable def c1171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0f3fcfff3003c30f
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tll.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tlr.values = true := by
  decide +kernel
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171trl.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171trr.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 12572948657
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefff4ccef33bcfdf0f7f3d33f4ffd
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00fff380330cccc0f
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 12636948657
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f3bffd33f7cfd3ff4cce
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 12764948657
noncomputable def c1174tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1174tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1174tll c1174tlr
noncomputable def c1174trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f38fceff38ccef3f4ffdfff7cce
noncomputable def c1174trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f03cc3f3003fc0f
noncomputable def c1174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1174trl c1174trr
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174tll_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tll.values = true := by
  decide +kernel
theorem c1174tlr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tlr.values = true := by
  decide +kernel
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1174tll c1174tlr (by decide +kernel) c1174tll_closed c1174tlr_closed
theorem c1174trl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trl.values = true := by
  decide +kernel
theorem c1174trr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174trr.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1174trl c1174trr (by decide +kernel) c1174trl_closed c1174trr_closed
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 14109268657
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03cfc0ffd3c3f403fd03f08303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 14109588657
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f03d0cff03ffc3c0c43ff00c0f030f0000c3f0300cfc030fc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0ff38033f03cfc0fc20c3380ffd00ff4f3fd3fff433ce
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 14109908657
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8aef9bb00022fbe6ec0a98df2bbb02a6395aeec0a988debbb0002201beec0002df2648c2a62b5aeec00005f2618000000000600a928000180000a0001230a98bd6bbb0
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54e6f9a990152b5df314054aef9a990001930ca0405480037950152fbe6a64a9adf379e401520000a04a9ae5779e42a6ab5de790a9abd779e42a6a37de7900000003281
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2389679024) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1359e6f95dd0000fbe4c09359aef95dd4d677cad775359806f5dd4d66fbe5775359bd6b5dd4d6795ad7740005f37cc5015395df3140000df7cc54d66b5ad7753598deb5dd
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152f5b235c054e56c8d7000037b225c0005f2c8970152b5b235ca9ae56b64e2a6a37ad938a9aad6b64e000a01bd898002aef96262a6af5ad938a9adf2b64e
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107975426) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22747249861) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x66f97df2bbe6f9b8df7caeef5dd6bb806fbe5637af2b5bd6b5ad77c980018000), (unpackWindows 4 3 5 0x2a6a02a40028000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2389679024) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107975426) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22747249861) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 14110068657
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03cfc0ffd003c4f0fd03f08303c3c0c433f0000c3f0300ffc00f31
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 14110228657
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c4fc31fffc0303c0f0f033f0fcfc3fc30000c3f030ffcc03ff0
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f3f03c080fc20cf38fffd00008fcfd003c4f0fd03ff40c02
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 14110708657
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c433fc0fff03ff0000c3f0300cfc0303c
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33ce0ff38fffd3c3f4f3fd03ff40ff2
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 14111028657
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce03cfc0ff23c3f40ffd0cf38303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 14111508657
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0310c0f033fc0fff00ff0000c3f0300cfc03ff0
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03fc833ce0ff380ffd03fc4f0fd3cff4fffd
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 14111668657
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cff03ffc3c0c43ff0000c3f0300cfc0303c
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33ce0ff38fffd3c3f4f3fd03ff40ff2
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14111828657
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf380f3f3c3f40ffd03fc8303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 15388948657
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f1fc3c400f13c3c433f13c0c4f0fcfc3f0303c000c3f030fc0f3f031
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffcf3833ce3cf38f0ce3c3f7f0fdfc338333f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 16669268657
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcf0fd0cf0833ce3c0c400f1000c3f0300c0f0c0fd
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 16669908657
noncomputable def c1187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3f33c03cf03f3cfc0f0333c000c3f0300c0f0f33c
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f13c3c7f0f10cfc7f0313c3f3f0fc3c0c400f1
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1187tll c1187tlr
noncomputable def c1187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc338f3c2fcf08f0ce3c30bf0c2fc0f4f0fdfc3f433c2
noncomputable def c1187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3cf3bf3ce0ccfff33f
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1187t⟩
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tll.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlr.values = true := by
  decide +kernel
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trl.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trr.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 16670068657
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4303c3c0c403310f3c033f0000c3f0300c3c03ff0
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0fc20ff0833ce03ff40cc203cf4f0fd00ff433c2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 16670388657
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3c3f433c20cf38f031000c3f0300c0f000f1
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 16670708657
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f23c3f400f1fc0f7f0fd3c0c4f0fcfc3f0303c000c3f030fc0f3f031
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffcf3833ce3cf38f0ce3cfcbf3f2fc338333f
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 16670868657
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3c3f433f20cf38f031000c3f0300c0f000f1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 16671028657
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcbf00e0cfc8f0f2fc3c8f3f2fc3f400f13c3f4303c000c3f0303c0c7f032
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3ccfff33f0fcfcf03ffc0fcf3cefc33833cefcf38333f
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 16671668657
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc433fc000c3f0300c0f03ffc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33ce0ff380ff203ff4fffd0cfc83ff2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 16671988657
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33f20cf380f3f3c0c400f1000c3f0300c0f0f0fd
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 18012948657
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fc30f30fc33f03f0cfc00f000c3c30c3c303c
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f73f13fc7ff103c70f1fff0c31f0c43f1
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff3bcce0f3b3ce033b0cef3f4ffdfff4cce
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfffc30cff33f330fcc3cc0cf03fc0cfc3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 18204948657
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38cfdf3f43cef0c40f100c3c3030f30f1
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf03fc0c0c3f00c303000f003300f303
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff03f30ffc3f3f0ffc3f30c3c3cf0c03f
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3cfff3f03ffcff
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 18332948657
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f31f3f3ffcf0c40f1
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f38ffdfcf4cfdf3f7ffd
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfc30c0ccc3f30ffc3
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 18524948657
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f38ccef3f4ffdfff7cce
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfc30c0ccc3f30ffc3
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 18652948657
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33bf0ce3c3f400f1fc0f7f0fd3c0c4f0fcfc3f0303c000c3f030fc0f3f031
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffcfcc33f33cfccf0f33cf3bf3cefc3cc333f
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 18716948657
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4ff103c4cf1f0f7cfcfff0c3c00c3c30f0f3c31
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffff3f3ccff30cfffce0ccc3ce333bcce3f38cf3
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 18844948657
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0cfcfd0f38fcef0c40f100c3c3030f0cfd
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffcfc3f33cfcf33fcc33f
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 18972948657
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffcf3f03fc3ff3c31
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cefff4ccef33bcfdf0f7f3d33f4ffd
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fffcc33f3cffcf3ff3833333ccff3
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 19164948657
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffdffc7c3dfcc40f1f3c7f3d
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcff3303cccf3ff3bc33f3383ce3f38333
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3fffcfc3f0cfccff
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 20508948657
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10f3f0f031003c4303c000c3f030033c030fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33ce00cfc30ce3ccf4ff3d3c3f43cce
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21852948657
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x585d8ce5576400014344e855000055593a15416174b3955d90585d0000d7440000000000c005245000003000001400002430000639535b48
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1f24b39564d401490000d11500001535b7c64000064e54501005240000140400000000c5010000113951406175700000b0d
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 134105745772) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400d1389800058ce54d8500000e54d485a17573a33a3550058400d174e4016139565d3985d5c02ce8d5400052ce54d85
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1564e55fc016100b3957700584e8ce55dc000054d4860316174000b3978585d2ce8ce5e1617633a3397800000d139517
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 134105943590) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8562233661749) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x8ce8cb3a33956633952ce5400d13a339564e0d13802ce39534000b0000c0000), (unpackWindows 6 3 6 0x584001f161740149000140000), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 134105745772) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 134105943590) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8562233661749) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 22172948657
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x152000e25400045d5281feee00016340000003281000b98bbf5005480002810001230ca04a9ebaadcc82ff6000ef10bfdd5b9bc4000a000123000000001802a4a00006000003646180000ad9192300028e2efd4
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5fb56eaef000198baa5c05f816eaef000156c8c0cbfd800b75e2ff756add780000e2ea97000a01c5c98002add56fd0000eab645bfbbbaad5e5017e01c76e405fb731db9015356e63d4002b731726
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22772657817) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x156e56ead5b26e6201c73170e2e6adc05b9d56d5ab0016d9180018000), (unpackWindows 5 3 5 0xbf2ff602a40028000), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22772657817) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 22364948657
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152000e254000000328100011754a0779b800058d2ef2000ef100028e2edd400000000600a928000180000a00012300548000281
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17605bab9c0003646303000156c8c0c0000e2ea972ef2002dd7800018c6303000ab755bb40003aad916000a01c5c9800048c6303
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099181241) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5bab56c80388e2e02dceab4005b646918c63180018000), (unpackWindows 5 3 5 0xbb2ef202a40028000), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099181241) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 22684948657
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x52ce54d8d0001d56597dd4000765965f750058c00d16ce636d700000b0d0052400034454000739565f75000000003140400050d13a354005240000140400050000090c0000000000c005245000003001636c00035d10000044e54501
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x76597dd8300775965965fc00075597dd8300774e55965fc000739535d4b0058c02ce55bc01dd5596597f00000344e545c000054d487030000197e01c0c000500344e2600001565f807800006597e01e1636c000b397801dd2ce55937
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 961761814) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1965f5597d965955964e5592ce5400d10d13802ce39534000b0000c0000), (unpackWindows 6 3 6 0x58c58db005240007000140000), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 961761814) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 22876948657
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xee6e000163405480038950000d91ca0405480002810000000ca0400045d52812f72000ef10bbcadd5bb42ef3f756ed0002800048c00000000600a928000180000b56cb6700028e2eed4
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17a05bab9c05dbbeeae7000156c8e0cbbcaddf75e2ef3f77dd780000e2ea97000a01c5c98002add56f50000eab645b79bbbeefd50176eab732779b816efd5000bf755bb4bdc800b75e
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25367616697) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7ddf5bbff7556ead5b200e2efb8717016e755a002c0018000), (unpackWindows 7 3 5 0x2f405d97b92ef202a40028000), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25367616697) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 23004948657
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x152000e254000000328100011754a0779b800058d2ef2000ef100028e2edd400000000600a928000180000a00012300548000281
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17605bab9c0003647383000156c8e0c0000e2ea972ef2002dd780001ce7383000ab755bb40003aad916000a01c5c9800048e7383
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25099181241) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5bab56c80388e2e02dceab4005b64791ce739c0018000), (unpackWindows 5 3 5 0xbb2ef202a40028000), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25099181241) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 23069268657
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcf0fd0330833ce3c0c400f1000c3f0300c0f00f3d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 23069588657
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3c3f40cc20cf38f031000c3f0300c0f000f1
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
