import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1115M : Machine 4 := unpackMachine4 12328237217
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x139dddef7c04e770bbdf0139d8def7c04e76000df0139d806f7c04e76f7bdf0139dbdf0bb04e7777c2ec139d8070bb00000000060165380001804e7637c2ec139dc2f0bb0
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x27237be1b409cbdef86d0012f833344004de0ccd1027201be1b4ab2800381d0013064b2c405580002814e76f85df0139dde177c00000000ca040048e0ccd1
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347963418560) c1115tll c1115tlr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2730bc36c809c8e0cdca027237c36c809cbdf0db2027377c36c8ab28000382000a000163809cbe1786d02730bbe1b409c8e1786d0273785e1b409c8070db2
noncomputable def c1115trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1377c199c004c2f0667000a38324bc0048df06670012f7c199c00041926170000f83289c000419448302737833728000324c483015601c185c0005e0ca27
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42075213258) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42108647533) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1785df0b8e1783250bc2ef83df01be001c2177ddef7bde37bc037de0c7c1838300018000), (unpackWindows 6 3 5 0x9c80ab001255940028000), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347963418560) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trl.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trr.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42075213258) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42108647533) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 12392237217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12cbbe194004c1978650012f7be19400000032812aca000e074004ddef86502723832f2009cb2ef7c00273065df0009cbdef7c0000000006016538000180027377bdf000558000281
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcbc289c0028e0c92f0000f7c289c05580706170001064985c0005df0a270000f85120c004b2f0cd20000c93120c004bdf0cd2000a0001638004c192cb2001377c33480005e14483
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x832f06499785df07be001c1977ddef7bde38300018000), (unpackWindows 5 3 5 0xab001255940028000), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 12584237217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55ca0c9250000c48ca04ab2800371d0156c8324940558000281000000006016538000180000106246000000003281
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c19282f0000e64185c0003250617000a37320bc0004a0c483000a0001638002c18958e0000c83120c055806e617
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20c93250732001ba506320c1b9906240018000), (unpackWindows 4 3 5 0x15655940028000), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 12648237217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3b8dd57652cef5755d9400041892812aca000dc74059b990bb19df2eabaac005580002810000000060165380001809df201baac00000003281
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166eab997c0003990617000a37320bc002d5cc84f2cef5733308000320c483000a0001638002b20c9a62cee3733308055806e617
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aea8dd57320eab8037320cab9837300018000), (unpackWindows 6 3 5 0xb3b80b3015655940028000), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 14184237217
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d33340f1ffc3c310fc7cf00fc00f000c3c3033c0ff0
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f0c0cc3f0cfcc3e33fbfcd0f34fcdf0c8ffe
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 14248237217
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd03c43f1f034ff0ffc0cf000c3c30f3c3c31
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfccfe3ffbc323f37fcd30f8303
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 14568237217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf34f0cdfc3340c31fffc0f031003c43ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfc303efc0c83f323ff37f3cd03f343fcdfff340f03
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 14632237217
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0fc3c0fcf0ff3c03f30000c3f0300ccc0f0f0
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd003c4f0cdfc337fff0fcfc03ff03ffc0f031
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303efff37f032030c83fcd3cf37f3cd03f34ffcd
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f03c0c333f3ccfc0f3f
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 14888237217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf334ff103c4cf1f034ff0ffc0cf000c3c30f3c3c31
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f0cccc3f0cffc3ef3fbc323f37fcd30fbffe
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 15144237217
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f0033c03cf03f3c030f03c3c3f030000c0f0303fcc3f0f0
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c33403f13c034ff0dfffc0f031fcfc03ff03ffc000f1
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f830fe3ff37ffcdfc0cbf3cd03f3433cd0f33403cd3cf343fcd
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3f00cfc333f03ccc303f0f0fcf33f
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 15208237217
noncomputable def c1125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c1125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c337f0cd0cf34fff1003c40cf13cfc7f00d
noncomputable def c1125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1125tll c1125tlr
noncomputable def c1125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff83f3efc3fbf3fefff37f03203f343fcd3ff34303e
noncomputable def c1125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3c0fff03f0ccfff33f
noncomputable def c1125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1125trl c1125trr
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1125t⟩
theorem c1125tll_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tll.values = true := by
  decide +kernel
theorem c1125tlr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tlr.values = true := by
  decide +kernel
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1125tll c1125tlr (by decide +kernel) c1125tll_closed c1125tlr_closed
theorem c1125trl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trl.values = true := by
  decide +kernel
theorem c1125trr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125trr.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1125trl c1125trr (by decide +kernel) c1125trl_closed c1125trr_closed
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 15336237217
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0ff3c033f03cfc3f0f0000c3f0303c3c0fcf0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf37f0cd0cf3400f13ffc3fff03c0c4f0cd
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc303e03ccfffcd03f343fcd3ff37f032
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f03fcc333f3ccfc0f3f
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 15400237217
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fbc3230f833f3334cf1f3c7c3100c3c3003c7ccd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 16680237237
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c0c00c3030f0c3c31
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef0c8cf2f3cbc3e
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 16680237257
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c30f033c31
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc3ef0c8cf2f3c833f
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 16680237337
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcf2f0c8cf230f8ccdf0c40f13030030f0c000cf033ccd
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 16680237357
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccdf0c40f100c3c30f030c0d
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33cbcf230f8c3f
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 16680237377
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30f8cf2f3cbc3ef3340f13337c0c00c3c30f0c7c32
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 16680237397
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3c8c3ef0ffc323337ccdf0c4030f0c3c0c03c4cf2
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 16680237437
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 16680237457
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 16680237477
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 16680237537
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccd03c7ffcf0c43f10ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcffe30fc33f30f8ff2ffc8cf2ff37c32f3c8cfe
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 16680237557
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 16680237577
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f034ccdf337c3100c3c30f0f00f1
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c8c3e33f8c3f
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 16680237597
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf337c3100c3c30f0f00f1
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fff3f33fc33ff3c8c3ef0f8f3f
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 18088237217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc330f8c03f00fcc3
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 18152237217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c3c3030c40f1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc3c0f8c3e330c33f
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 18408237217
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c20f95d000a3843154002be0f95d000107c30d4ab2800391d015601c30d40004210c350000000ca0405bc2107e001560000a0405bc1f07e0000000006016538000180016e3841f800004308281
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6c210863016a01c218c0068e10863001af83e12c0028e18aaf2ada000e12c006c20f84b000107c9a5c0004218403015601c9a5c002c218ba2000a0001638002be18ba20000f86100c0004218697
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x210c3e18842038420f80070841ef83c0018000), (unpackWindows 4 3 5 0x15655940028000), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 18472237217
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c30f0c4cf1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff30c33f3cfff3ef0f833e3cf8cc3
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 18728237217
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 18792237217
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3e33cc33ff0c8ccdf337c3100c3c3003c4c3e
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 19048237217
noncomputable def c1147tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc334fff1fc034f0cd003c40cf1000c3f0303c0c4f3f1
noncomputable def c1147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fbf0320c0f83f3e0ff34ffcd3cf37f3cd03f37ffcd
noncomputable def c1147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1147tll c1147tlr
noncomputable def c1147trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf3f3fcfcc3ff33c3cff0f3ffffbf03303ccc33f3
noncomputable def c1147trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3c0fff03f0ccfff33f
noncomputable def c1147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1147trl c1147trr
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1147t⟩
theorem c1147tll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tll.values = true := by
  decide +kernel
theorem c1147tlr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlr.values = true := by
  decide +kernel
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1147tll c1147tlr (by decide +kernel) c1147tll_closed c1147tlr_closed
theorem c1147trl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trl.values = true := by
  decide +kernel
theorem c1147trr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trr.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1147trl c1147trr (by decide +kernel) c1147trl_closed c1147trr_closed
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 19112237217
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccf33ffbffef3ccc3ef337c3203c4030f0c3c3133343fe
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 20520237237
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c30030cc0c30c30cc03c0000c000c3f030003c3000c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f333cccc0f3333ccc033330cccc0330c0ccf0330cccc
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337c3f13c034f0cd00fc703f13c0c400f1c03c4c3f1
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f0ccff333f3ccfc303f0c0f830fecc3fb303f
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 20520237277
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f13c0c4fcccff333f0310f330ccccf33300ccc000c3f030c33333ccc
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f0ccfcc33ef0cfb333f00cf8303e3c0fbf0cdcc3c4f0cdfc0cb033e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 20520237337
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c33ff00030c0cfcc00f000c3c300cc3cf0
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf1f333fccfc300cc3333c31
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffefcf8cfef3f8c3f
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 20520237377
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1abb80038c9001a393d74400000032812a4a000e476292800391d5de2393e8900548000281000000006012538000180000a393e892f148000281
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc5201c9e5eed58072bbe6aef27d1b1805480727975de2000123800049f46962a4a0000e0a2928000382000a00012380d58072bbe
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612372571601) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe4393c0018000), (unpackWindows 12 3 5 0x6aeebbc5776800dbb5606aef1480a98a4a54940028000), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612372571601) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 20520237437
noncomputable def c1153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f3133f3cfcfff00f1
noncomputable def c1153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1153tll c1153tlr
noncomputable def c1153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c1153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffefcf8cfef3f8c3f
noncomputable def c1153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1153trl c1153trr
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1153t⟩
theorem c1153tll_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tll.values = true := by
  decide +kernel
theorem c1153tlr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tlr.values = true := by
  decide +kernel
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1153tll c1153tlr (by decide +kernel) c1153tll_closed c1153tlr_closed
theorem c1153trl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trl.values = true := by
  decide +kernel
theorem c1153trr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153trr.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1153trl c1153trr (by decide +kernel) c1153trl_closed c1153trr_closed
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 20520237457
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0df3c43f1f0c7f3103c7ff1
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 20520237477
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0fc7ff1f0340f1fff3c31fcc7cf1
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3ef0cbf32f334fcdff37cf2
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 20520237497
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33ffc0c8f0cdfc334303e3c0c4fcfcff3f00cfc000c3f0300f3f000f1
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 20520237537
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f3ff0f0f3f3c03c3cf000c3c30fcc03f0
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3eff37c323337ccd3f37f32
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffefcf8cfef3f8c3f
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 20520237577
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0d03c7cf1fff3c31fcc43f1
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efccbcf23f37fcdf0c83f2
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffe33fbcfe0ff8c3f
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21800237217
noncomputable def c1159tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dcb8250000b82ca04a92800371d6a4a000dc766d4800028100000000601253800018001520000a040000003281
noncomputable def c1159tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b36ae0b84d9b66b82db04002ae0b84d2cdab82e1366d98dcb6c16cda372e0966d980036b90166372db04059ae0b6c1
noncomputable def c1159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770558441509) c1159tll c1159tlr
noncomputable def c1159trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c1709ae000ae5c26b8b36b9709ae6cdae5c26b8b36806e9ae6a4a0000e08002800048e6cda0001239b36806e9ae
noncomputable def c1159trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9c1705b70166e5c16de6d9b9705b7016705c16dc00039705976cdb05c26b8054806e5979b5201b965c0004170597
noncomputable def c1159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770612595118) c1159trl c1159trr
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562562) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x105c1cb8006e5c16372c0018000), (unpackWindows 10 3 5 0x26d980b36cda59b66d480a96a4a54940028000), c1159t⟩
theorem c1159tll_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tll.values = true := by
  decide +kernel
theorem c1159tlr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tlr.values = true := by
  decide +kernel
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770558441509) c1159tll c1159tlr (by decide +kernel) c1159tll_closed c1159tlr_closed
theorem c1159trl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159trl.values = true := by
  decide +kernel
theorem c1159trr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159trr.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770612595118) c1159trl c1159trr (by decide +kernel) c1159trl_closed c1159trr_closed
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562562) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 23080237237
noncomputable def c1160tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f3003c033000c3030f0c3330
noncomputable def c1160tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30c0cf03000c0fc33f0ffc300c
noncomputable def c1160tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c1160tlll c1160tllr
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1fcc40f133c7fcc0f333ccc330f0cfc300ccf333c31
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1160tll c1160tlr
noncomputable def c1160trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0dffc4c0df037f0d
noncomputable def c1160trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcb0f2f0cbf3203c8cf2
noncomputable def c1160trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1160trll c1160trlr
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3fc0fcc3f0cffffef3f8ffec3f8f3efcf80fe33f803f
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tlll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlll.values = true := by
  decide +kernel
theorem c1160tllr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tllr.values = true := by
  decide +kernel
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c1160tlll c1160tllr (by decide +kernel) c1160tlll_closed c1160tllr_closed
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trll.values = true := by
  decide +kernel
theorem c1160trlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trlr.values = true := by
  decide +kernel
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1160trll c1160trlr (by decide +kernel) c1160trll_closed c1160trlr_closed
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 23080237257
noncomputable def c1161tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x734022079d0734d00881e741cd3434d87910d34d0d361e447955c00034d80734d00361e4434d3400d87911e557000003000000000000c00b147000003000073400d8791001cd0d361e44
noncomputable def c1161tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x152c50000d81d0056c00d8811400000000c5017952c0000203452c50000d81d34d35882079d0014b000005010001d882079d001cd62081e741cd35882079d1e54b00000501
noncomputable def c1161tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 232327674863220) c1161tlll c1161tllr
noncomputable def c1161tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3c362081d4778f0d88207534d7800d35584778f0002207535e3c000881d4735e0000d56134d780003558477950034d85d1de5400036174d7950000d85d35e5400d36174735e0034d561
noncomputable def c1161tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xd79500000b0e00001881d3c5952c50000070200002081d1c08000500000b0e1cd7836205604d35e0d8815811cd7800085604d35e00021581007783620560452c500000702
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237009407320181) c1161tlrl c1161tlrr
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 533653985042501) c1161tll c1161tlr
noncomputable def c1161trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1c361135e801cd0d844d7a00779881d3d58735e62074f5634d79881d3d5801de00874f561cd78021d3d58d7950d845b2e0001436116cb877950d845b2e35e5400032d38d35e00874f56
noncomputable def c1161trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x782074d7a00736081d35e801cd22074d7a1cd34881d35e8d34d22074d7a1cd35361135e8d34d4d844d7a34d34361135e800074d844d7a00735361135e8000722074d7a
noncomputable def c1161trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 126774776450426) c1161trll c1161trlr
noncomputable def c1161trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xd35e00881d3f00001882074fcd79500021d2f00778022074fc735e00881d3f0052c00d8445de54b0036111734d36081d35e877950036178235e5400d85e08779500021d2f
noncomputable def c1161trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x77950d881d6f35e54362075bc735e0d36115734d7834d8455c00050d881d6f1cd7800d8455cd35e003611571cd79882074fcd35e62081d3f0077800d8455c01de0d361157
noncomputable def c1161trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2054639066431) c1161trrl c1161trrr
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 126776731192698) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 237034950104866) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x188200d88002200d36000d80034c00080000c0000), (unpackWindows 15 3 6 0xd35e1cd7801de35e54779534d34734d00735e54b0052c000754b1452c5000140000), c1161t⟩
theorem c1161tlll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlll.values = true := by
  decide +kernel
theorem c1161tllr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tllr.values = true := by
  decide +kernel
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 232327674863220) c1161tlll c1161tllr (by decide +kernel) c1161tlll_closed c1161tllr_closed
theorem c1161tlrl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlrl.values = true := by
  decide +kernel
theorem c1161tlrr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlrr.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237009407320181) c1161tlrl c1161tlrr (by decide +kernel) c1161tlrl_closed c1161tlrr_closed
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 533653985042501) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trll.values = true := by
  decide +kernel
theorem c1161trlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trlr.values = true := by
  decide +kernel
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 126774776450426) c1161trll c1161trlr (by decide +kernel) c1161trll_closed c1161trlr_closed
theorem c1161trrl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trrl.values = true := by
  decide +kernel
theorem c1161trrr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trrr.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2054639066431) c1161trrl c1161trrr (by decide +kernel) c1161trrl_closed c1161trrr_closed
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 126776731192698) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 237034950104866) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 23080237337
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 23080237377
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3334c0df034f0d03c7cf1f0c4f31fcc7ff1
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbff200f8c3efcc80f23f37fcdf0cbcf2
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 23080237397
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 23080237437
noncomputable def c1165tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1165tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1165tll c1165tlr
noncomputable def c1165trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1165trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1165trl c1165trr
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165tll_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tll.values = true := by
  decide +kernel
theorem c1165tlr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tlr.values = true := by
  decide +kernel
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1165tll c1165tlr (by decide +kernel) c1165tll_closed c1165tlr_closed
theorem c1165trl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trl.values = true := by
  decide +kernel
theorem c1165trr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165trr.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1165trl c1165trr (by decide +kernel) c1165trl_closed c1165trr_closed
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 23080237457
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 23080237477
noncomputable def c1167tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1167tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c1167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1167tll c1167tlr
noncomputable def c1167trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c1167trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c1167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1167trl c1167trr
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tll_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tll.values = true := by
  decide +kernel
theorem c1167tlr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tlr.values = true := by
  decide +kernel
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1167tll c1167tlr (by decide +kernel) c1167tll_closed c1167tlr_closed
theorem c1167trl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trl.values = true := by
  decide +kernel
theorem c1167trr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167trr.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1167trl c1167trr (by decide +kernel) c1167trl_closed c1167trr_closed
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 23080237537
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf03f0ffc3f3000c3c30f3c0c3c
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d0fc7ff13037f3103c7ffc0ff0ffcf0c7cf1
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8f3ef3cbff230fbc32fcc8fcd3337ccdff340f2
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ffbffe03f8cfef3f803f
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 23080237577
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccdffc4c0dfcc40f1f3c7c0d
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3e03cbcf2ff37c32fccbff2
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 23080237597
noncomputable def c1170tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c1170tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcdf0cbccdfc34ccd3f34c0df037cf1fcc40f1ffc4f0d
noncomputable def c1170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1170tll c1170tlr
noncomputable def c1170trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8cfefcf80fef3f8c3ef0f83f203cbcf2ffc8f3e
noncomputable def c1170trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c1170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1170trl c1170trr
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170tll_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tll.values = true := by
  decide +kernel
theorem c1170tlr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tlr.values = true := by
  decide +kernel
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1170tll c1170tlr (by decide +kernel) c1170tll_closed c1170tlr_closed
theorem c1170trl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trl.values = true := by
  decide +kernel
theorem c1170trr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170trr.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1170trl c1170trr (by decide +kernel) c1170trl_closed c1170trr_closed
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 24744237217
noncomputable def c1171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156d8b668400035032812aca000dc740558000281000000006016538000180000116a06000000003281
noncomputable def c1171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aca0000e0973bb694a455cef4a5291573bb9b4a455cee373691573bb62da455cef48b691573bc5b4a45
noncomputable def c1171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23037401505) c1171tll c1171tlr
noncomputable def c1171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe6c5a5c000362d403015601b9a5cab9b691bb6000b16a1638ab9b9b1bb62ae716c6ed8ab9d291bb6
noncomputable def c1171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae74a5237cab9c5b48df2ae6da5237c055d2916cf000a37362bc002d22d8af0156da45b3cab9b9b48df
noncomputable def c1171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73078423) c1171trl c1171trr
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x14a51b4a45b473694a45b48c5b1736201ba916b62d1b9b16a00018000), (unpackWindows 5 3 5 0x1573015655940028000), c1171t⟩
theorem c1171tll_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tll.values = true := by
  decide +kernel
theorem c1171tlr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tlr.values = true := by
  decide +kernel
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23037401505) c1171tll c1171tlr (by decide +kernel) c1171tll_closed c1171tlr_closed
theorem c1171trl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trl.values = true := by
  decide +kernel
theorem c1171trr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171trr.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73078423) c1171trl c1171trr (by decide +kernel) c1171trl_closed c1171trr_closed
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 24872237217
noncomputable def c1172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff03c0c43f30000c3f0300ccc033f0
noncomputable def c1172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0f320c0fbf032fc3340ccd03f340c32
noncomputable def c1172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1172tll c1172tlr
noncomputable def c1172trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fc0cff0f3fcf33f00f0c0fc30ccfff33f
noncomputable def c1172trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c1172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261375) c1172trl c1172trr
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1172t⟩
theorem c1172tll_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tll.values = true := by
  decide +kernel
theorem c1172tlr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tlr.values = true := by
  decide +kernel
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1172tll c1172tlr (by decide +kernel) c1172tll_closed c1172tlr_closed
theorem c1172trl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trl.values = true := by
  decide +kernel
theorem c1172trr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172trr.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261375) c1172trl c1172trr (by decide +kernel) c1172trl_closed c1172trr_closed
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 25128237217
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aca0000e08004b634a4d00131a52934004d294a4d0000000ca04ab2800371d00000000601653800018001560000a04004b9b1a35
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dcd8af0000d8d269c00046949a700014a5269c055806e6970000d8b520c000469348300014a4d20c00039b1697
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa5291a51b1a39b100dc37340018000), (unpackWindows 4 3 5 0x15655940028000), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 25192237217
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001638004b9b1bb6026eda5291409bd294a452aca0000e08ab2800371d026e373691405580002810000000060165380001800000000ca0409bb9b4a45
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b6948df00134a5237c00052919a7000a37362bc004b9b48df015601b9a5c00039b169700134a46f38000362d483000148cd20c00036919a7
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265179598) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x294a369473694a45b48b9b100dc37340018000), (unpackWindows 5 3 5 0xab001255940028000), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265179598) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 25384237217
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc33fe0fffbf0323cf34ffcd0c0fbf0cd03fc4f0cd3c0c40030fc0c00ff0003c4fccd
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffffcff0f3fcfcff0fcfc333f3ccfff33f033fc03ff
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
