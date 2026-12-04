import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c2219M : Machine 4 := unpackMachine4 15450359217
noncomputable def c2219tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ae987626e010a61d89b8042989de6e1aba5dd89b8042977626e1aba5e779b8042979de6e1aba00779b800000000601ab40000180042801de6e1aba62779b8
noncomputable def c2219tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x41b89dd735ab6ddd85cd6adb79dd734106de775cd6adb89dd7360d58003ba16ada01dd734cd58003ba1019a0001635ab6800058d5b56000ee8410680775cd
noncomputable def c2219tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2219tlll c2219tllr
noncomputable def c2219tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3356ec4ef456d5bb13bd15b573bcef460d5cef3bd100213bcef460d58ef3bd100203bcef44cd58ef3bd16adb8761734106e1d85cd5b563bcef44cd5cef3bd1
noncomputable def c2219tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x106de7772e019b89ddcb8106807772e019b79ddcb9ab6de7772e00018762068066807772e0020ec4ef44000006530200017762069ab6807772e
noncomputable def c2219tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256396172241) c2219tlrl c2219tlrr
noncomputable def c2219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70562710989) c2219tll c2219tlr
noncomputable def c2219trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83563bbb0d80080eeec36000c3bbb0d8cd58eeec365b563bbb0d8066e1d872e6adb8761cb9ab6ddd872e041b89ddcb8066ddd872e041b7761cb8106e1d872e
noncomputable def c2219trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e77842000189de1096d5bb0ec368356ec3b0d80083b0ec3600213bbb0d80033b0ec3633573bbb0d96d5ceeec3683573bbb0d8cd5bb0ec36
noncomputable def c2219trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 888073270) c2219trll c2219trlr
noncomputable def c2219trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83573bcdb7c0084ef36df83563bcdb7c0080ef36df5b573bcdb7d6d580036df8356000db7d6d5800040300018762108cd58000403000c000da5d6d58ef36df
noncomputable def c2219trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d5bb0ea630020ec3a98e0d5ceeea6300213bba98d6d5bb0ea6383563bba98c0080eeea638356ec4db7c0083b136df5b563bba98d6d5ceeea63
noncomputable def c2219trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569201403615) c2219trrl c2219trrr
noncomputable def c2219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98404418) c2219trl c2219trr
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835799115566) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x61d8bbb189def3b807776273bcc779bb0e9ddc3bb80018000), (unpackWindows 9 3 5 0x10041ad5b4066c1ab5b5666ac0030000), c2219t⟩
theorem c2219tlll_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlll.values = true := by
  decide +kernel
theorem c2219tllr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tllr.values = true := by
  decide +kernel
theorem c2219tll_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2219tlll c2219tllr (by decide +kernel) c2219tlll_closed c2219tllr_closed
theorem c2219tlrl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlrl.values = true := by
  decide +kernel
theorem c2219tlrr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlrr.values = true := by
  decide +kernel
theorem c2219tlr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256396172241) c2219tlrl c2219tlrr (by decide +kernel) c2219tlrl_closed c2219tlrr_closed
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70562710989) c2219tll c2219tlr (by decide +kernel) c2219tll_closed c2219tlr_closed
theorem c2219trll_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trll.values = true := by
  decide +kernel
theorem c2219trlr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trlr.values = true := by
  decide +kernel
theorem c2219trl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 888073270) c2219trll c2219trlr (by decide +kernel) c2219trll_closed c2219trlr_closed
theorem c2219trrl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trrl.values = true := by
  decide +kernel
theorem c2219trrr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trrr.values = true := by
  decide +kernel
theorem c2219trr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569201403615) c2219trrl c2219trrr (by decide +kernel) c2219trrl_closed c2219trrr_closed
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98404418) c2219trl c2219trr (by decide +kernel) c2219trl_closed c2219trr_closed
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835799115566) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 15453559217
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f4c3d3fc7ff1f0f7cf103c4cf10fc0030c0c00f0f0c43f1
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffff3f0cfcf3f03fc303ff3bc030f383c2333bcce3f3bc3f
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 15463159217
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3c4c3df0f40f100c3030f0c4cf1
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffffbc03f0fc3fe0f08cfef3f8ffe
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 15466359217
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c3df0083c2c3c4cf100c303003c7cf1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffffec00fc030ffb3fef0f8cfef3f8ffe
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 15469559217
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ffbc03f0f7cf130f40f100c303033c43c2
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 15479159217
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f7c3d33f43fd0fc4cf1f3c7c3100c303003c4c3d
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffef00c3fe33fbcfe3ffbc3f
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 15482359217
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f4cf1f3c7c3100c303003c4c3d
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3f03ffcff3ffbffe33fbcfe0ffbc03
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 15485559217
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fd00f0bf03d0cff4f3fd3c3c7f0f1000c3c030003c4303d
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff0ff03ffc3ffffc00c00ff3cffbf3fe3c00cf0ff
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 15552759217
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000cfc2ff0bc030f08002c00b0f100c00f130f73c2
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 15616759217
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff003ff08003f00c3c2cf0b0f100c00f130f4fc2
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 15744759337
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2f00c0f100c000c3030c3d
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 15744759497
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0bc0303c403030f0c3d
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 15744759537
noncomputable def c2231tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ed7e6799b434560b4f2f1ed7da799b47b5e005a6d22b7da799b48adf99e66d0068da799ac01a399e66b00006679a98000000006000002279a9801a200226b22b780169b4
noncomputable def c2231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b780166cd7b5e0059b362b780086cd00013cd4a04068800058d7b5e0021b340030113cc4000d3ccf3116f6cf33cbc6bda0b4f2f0d15cf33cbc6bdb3ccf2f00000003281
noncomputable def c2231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578000792764) c2231tll c2231tlr
noncomputable def c2231trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30003897000d3cd625c00066a530201a399e575400000653023456000100ded7e6796cd01a289e5755ed7da796cd7b5e89e5b362b7da796cd8adf99e5b34068da795d5
noncomputable def c2231trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5bdb3ccdf9daf6cf337e75bda0b4df9daf682d37e734573ccdf9d6f681137e76bda044df9daf68000b5b6bda0002c8d6f68000b5b3456044df9cd1582d37e7
noncomputable def c2231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577997830947) c2231trl c2231trr
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385756264141) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x199e6d3ca279002d3cd679982d3022600200018000), (unpackWindows 8 3 5 0x1a2f6be2b7b5ed5bda68ac0030000), c2231t⟩
theorem c2231tll_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tll.values = true := by
  decide +kernel
theorem c2231tlr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tlr.values = true := by
  decide +kernel
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578000792764) c2231tll c2231tlr (by decide +kernel) c2231tll_closed c2231tlr_closed
theorem c2231trl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trl.values = true := by
  decide +kernel
theorem c2231trr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231trr.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577997830947) c2231trl c2231trr (by decide +kernel) c2231trl_closed c2231trr_closed
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385756264141) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 15744759597
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0bc0303c403030f0c3d
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 15808759217
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff30f403003c43c2
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 16071159217
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c3d33f7cfd03c70f100c3c30f0c703d
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cfc3f03ffcce3f0bfc23338c33
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 16074359217
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f400203f70fd33f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0ccc3ff0fcccef33bfc2cf08fc2c038033
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 16077559217
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08c3d33f7cfdf0c40f100c3c3030c70f1
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03fc0ffc3f333bcceff080cec33bc33
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 16093559217
noncomputable def c2237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4ff000c3c3033c3c31
noncomputable def c2237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdffc4c3df0f7cfd
noncomputable def c2237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2237tll c2237tlr
noncomputable def c2237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc330cccfce333bcce0f3bfce
noncomputable def c2237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2237trl c2237trr
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237tll_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tll.values = true := by
  decide +kernel
theorem c2237tlr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tlr.values = true := by
  decide +kernel
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2237tll c2237tlr (by decide +kernel) c2237tll_closed c2237tlr_closed
theorem c2237trl_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trl.values = true := by
  decide +kernel
theorem c2237trr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237trr.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2237trl c2237trr (by decide +kernel) c2237trl_closed c2237trr_closed
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 16103159217
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0fff3f83c233fbc3333f4c3df0f7c3100c3c3003c7cfd
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 16106359217
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c0203f70fd33f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0ccc3ff0fccfef3fbfc2cf08fc2f0fb033
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 16109559217
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f03ffcfe0f08cfef0ccc3d33f7c3100c3c3003c7cfd
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 16119159217
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c4c3d
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffcfefff43c233fbc33
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 16122359217
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0f08cfdf3f4ffd03c4c3d00c3c30f0c7c3d
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0fff3fc3fffffbc33f3f83fe3ffbc3f
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 16125559217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3ff3fbc3303fc3c233f7cfd03c4030f0c3c3130f4cfe
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 16192759217
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccfc2ff0bc330f08c02f00b0f100c00f130f73c2
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 16256759217
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc0ff30f403003c43c2
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 16384759237
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcf08fc2f0cf0f130f4ccc00c300c03c43c2
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 16384759257
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303fcfc20f0b3c230cf03dc3c403d333003003330cc03c4c3d
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 16384759337
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f4333d0ff3000f10c0f430cc0f330030c000c00c3003c3033cc
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fcfcf33cfccfff33ccccff3300f08f0333f0ccf0f3
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 2) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 16384759457
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f43c2f0cc0f100c0cfcf3f0c3d
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 16384759557
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfffd0f080ff0ff4c3df0f7cfc00c0cfc03c4ffd
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 16576759217
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cc0ff33ffc3d00c00f130f43c2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 15360775237
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f43c2033003000300f1
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 15360775257
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c203fc3fd03f4cfd3ff403d03c43f1033003003c03f00f30c3d
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 15363975277
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0800e03c40300330c3d
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 15395975277
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2705ddb76c0362776ddb00d8980776c05c1601ddb0270580776c05c1776ddb000030009c3c000c3ba70f270580001800000000060170580001803626000060000336e9c3c
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04067800048d3626dbb617000300776e0000d76ddb80d898eed85c5c16dbb61717058eed85c9c16000e170d89800385c9c163bb6172705b6ed85c
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582024374364) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6c36edbcd00000194c0806c0003bcd019e01dd2d4067ddb74b501b03bb6f371380eedbad82e0dbb6eb71380003bad0000dbb6a660b80003bad82e03bb6eb713836edbad
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3bb5f5c00336ed7d782e176dd6db1385db75b6000c000de5c06c5db79a682e001dd6d806c00009a682e0000163b138000058e01b001de69b13800775b6
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98259714) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15653529) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb80776dda3bb40018000), (unpackWindows 8 3 5 0x1b06c4f13841709c16b82c0030000), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582024374364) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98259714) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15653529) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 15360775337
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3d0f080f100c03300330c3d
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 15424775377
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fc3020f0800303c4c3d00c000c0330002
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 15488775377
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f40cc00c00f00fc03cc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030c3c303fc30233f43fd3ff43c2
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 15744775377
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080c303c4c3d00c03300330f3d
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 15872775377
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2030cc3d00c00cc03c4302
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 15936775377
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fc3c2000c30330f4f3d00c00cc03c4302
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 1) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 16128775377
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00cc03c4302
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 16384775377
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f08ffd0c080f330f40f10fc40cc00c03f00f30cfd
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 16448775377
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f333f43f130f43cc00c00cc03c4ffd
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 16512775377
noncomputable def c2265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00cc03c4302
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2265t⟩
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  decide +kernel
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 16576775377
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c083c20fccc3d33f43cc00c00cc03c4ffd
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 15424775397
noncomputable def c2267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f08cfd3ff43030fc43cc03c43f000c00f00330c3d
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2267t⟩
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  decide +kernel
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 15488775397
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0830303c40300330c3d
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 15744775397
noncomputable def c2269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20c0cc3d00c00cc03c4f3d
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2269t⟩
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  decide +kernel
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 15872775397
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2000c30330f4f3d00c00cc03c4002
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 15936775397
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f080030c0cc3d00c00cc03c4f3d
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 16064775397
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fcffd33f43fd0f083f10f300f13fc003033c03f00330c3d
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 16384775397
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f08cfd3ff433330f40f10fc40cc00c00f00f30f3d
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 16448775397
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20cccc3d00c00cc03c4f3d
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 16576775397
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3c20ccc3f333f4c3d3cf43cc00c00cc03c4ffd
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 15360775437
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfd0f08c3dfff00f133f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 15360775457
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c403003f0c3d
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 15363975477
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c303003f0c3d
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 15421575477
noncomputable def c2279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2279t⟩
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  decide +kernel
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 15421575497
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f130f43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f0f08cfef3f80ff
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 15360775537
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f4ffd0f080f10fc40fc00c03f00ff0c3d
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 15360775557
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfd3ff43c203c43f100c00fc0ff0c3d
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 15360775577
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c403003f0c3d
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 15424775597
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 15488775597
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3ff4cfd0ff43c230f40f10fc40fc00c03f00ff00fd
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 15616775597
noncomputable def c2286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2286t⟩
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  decide +kernel
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 15744775597
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c233f4ffd0f0c0f130f40fc00c03300ff0f3d
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 15872775597
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0c30c083c20f0cc3d33f43fc00c00fc03c4ffd
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 15936775597
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0c0c3c2000c3c333f4c3d3cf43fc00c00fc03c4ffd
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 16064775597
noncomputable def c2290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c233f4ffd0fccffc03c4cfc00c00fc0ff0c3d
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2290t⟩
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  decide +kernel
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 16128775597
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 16256775597
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3df0f43fc00c00fc33f0ffc
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f33ff7ffd0f080ff
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 16384775597
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c233f4ffd0fcc0f10fc40fc00c03f00ff0c3d
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 16448775597
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43c20fcc3f130f43fc00c00fc03c4cfd
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 16512775597
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 16576775597
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 15360783217
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fd3ff43c230f40fd00c00f10fc4cfd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 15434391217
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00380ce000c00200c00f130f43c2
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 16074391217
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fc3c200380ce30f40fd00c0c3003c4002
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 15466391217
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff03fbfc230fb0fecf0bc020f0b0f100c00f130f4fc2
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 16106391217
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fdf00b0f100c0c3003c4c3d
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0fe3f0bfc230fb0fe
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 15360799217
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c203fc03003c4c3d
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 16643847237
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03300f100c30300030cf1
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 16643855257
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c3030033000d
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 16643895257
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c3030033000d
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 16643983257
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c3030033003d
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 16643847277
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e30383ce03c4cf100c303003303c2
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 16771847297
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308cf130080c200c40f100c303003330f1
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fc3cecf08fc2303b3ce
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 17411847297
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b0f133c4c020330c3100c303000300f1
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff0f3b3ce30380cec338033
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 16643847337
noncomputable def c2310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf300fcc33fc000cc03330c0f0333c00330000c0c03003cc0c3f0
noncomputable def c2310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0fc3803ce03f3803c20c03833f10c3c40cf10ffc4330e
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2310t⟩
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tl.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tr.values = true := by
  decide +kernel
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 16771847357
noncomputable def c2311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf100cc7033130cc700cc000c0c030003330031
noncomputable def c2311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330830c2cc30b30020c3c730f10c008c0c2
noncomputable def c2311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2311tll c2311tlr
noncomputable def c2311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ce30f08300e00f3803c2333083cc2cf30b03c2
noncomputable def c2311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc33f003fc033f3000f003f300ff033f
noncomputable def c2311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c2311trl c2311trr
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2311t⟩
theorem c2311tll_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tll.values = true := by
  decide +kernel
theorem c2311tlr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tlr.values = true := by
  decide +kernel
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2311tll c2311tlr (by decide +kernel) c2311tll_closed c2311tlr_closed
theorem c2311trl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311trl.values = true := by
  decide +kernel
theorem c2311trr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311trr.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c2311trl c2311trr (by decide +kernel) c2311trl_closed c2311trr_closed
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 17411847357
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00830c20c3c4c331003c730f1cc0c700cc300c7000c000c0c030003300331
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f003fcc03f30f38c03300cfc300e3033b3cc2033083cc200f0803ce
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 17027847377
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c430f100f3000cc033300fcc30fc0c0f0333c00330000c0c03003cc0cff0
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff03f0c00ff0330c0fce0030c03c30fc38300e0cc380f020ffc4030200f0803ce
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 17347847377
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fcc0e0f0800e0f380f133c4c0c00c30300330302
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 16771847397
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e0f3830303c4cf100c303003303c2
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 17027847397
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c70cccc300cc0f333f0003333000c3030c3c300c
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc303000cc033c0ccce0f38c0e3fc43c23c38fce
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 17091847397
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3000cc03030cff000030030c333c0cf30303c0cc30000c0c03030cc0c3f0
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc430020f3c400f10c3c433f10ccc40c310f0c4003100f300fcc0c0c43f31
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00300f3800ce033380fce0cc38300e0f03800c20cc083f0200f083f0e
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc003f30f0ccfc3030fccf033030cc3033300c030303c0cccc3
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 17411847397
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e0f3833303c4cf100c303003303c2
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 17667847397
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c70cccc300cc0f330f0cfc333000c303003c300c
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3333f38c333cccf0e33383c20fc4ff130383ce
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 17731847397
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c430f10333003cc03f30c3f033fc0c0f0000c0c030333c000cc
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff03f38033303ccc330e0fc3803c20cfc43ff10c03803ce
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 16643855437
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4c3c03f00f1f0c003c00c303030c303c
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3cecf380ffcf08fc2c334ccd0f08c0e
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 16643871437
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f133c4c3c00c3030f0c00fc
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3ce03fcc0ecf08fc2c0383ce
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 16643895437
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f3c30f033c33f03cc0330ccc0c3000c3030f0c3f30
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc0ff0cfcf3f33fc03f0f3cfcf033c30f3c3cccf30fc
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343c2cf37ccd0f34fcdc337ff10337cf1c3c4cf13fc4ccd
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff3f3bfcec3fccce0f38c0e3f0bfc23c3b3ce
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 16643935437
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c7c3c03f3c3000c303030f30fc
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3ce3f3bfceff08c0e0f0b3c23f083ce
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 16643943437
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4c3df0f4cf103c70f1f3c70fc30f00fcf0c0030c0c0c30c0f3c31
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff380ffcf3bcce0f38fce3038fc2ff083c233f7cfdcf08cce
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 16643951437
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c4cf1f3c40fcc3f3c3000c303030f00f1
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3ce3f3bfce303bc0ecf08fc2ff083ce
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 16643975437
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fff00f1cff3cfc0ff0ffcc3f3c3c03f3c3000c303030f0cfc
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f383cecf3bfceff0b3c23f0bcfdf3c4cfd0f08c0e
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 16643983437
noncomputable def c2328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c03f30fcf0c303c00c303030c0c3c
noncomputable def c2328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1cff0ffcfff0cf1
noncomputable def c2328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2328tll c2328tlr
noncomputable def c2328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08ffdfff43c2f3f43fd03f70fd33f73fd
noncomputable def c2328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf38fce3038cce0f3bfce
noncomputable def c2328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2328trl c2328trr
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2328t⟩
theorem c2328tll_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tll.values = true := by
  decide +kernel
theorem c2328tlr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tlr.values = true := by
  decide +kernel
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2328tll c2328tlr (by decide +kernel) c2328tll_closed c2328tlr_closed
theorem c2328trl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trl.values = true := by
  decide +kernel
theorem c2328trr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328trr.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2328trl c2328trr (by decide +kernel) c2328trl_closed c2328trr_closed
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 16643991437
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380ff33f43c230380fc03c7c3000c303030f0cf1
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 16643855457
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c303003f0c0d
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 16643895457
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce03fcc0e30343c20338c3103c403c00c303003f0cf1
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 16643911457
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce03fc3c20038c0e03c4cf100c303003f0c0d
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 16643935457
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7cf130f70f1f0c40f133c70fcf0f00fc00f0030c0c3c30c0f0c31
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff380ffcf3bcce0f38fcec338c0e0338fc20f0b3c2ff08cce
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 16643943457
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf130f7c3103c70f1c0f00fc00c303000f0c31
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc3cecf380ff033b0cecf08fc23038cce
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 16643975457
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c303003f0c3d
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 16643983457
noncomputable def c2336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c3f03fccff303c00c303000f00fc
noncomputable def c2336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f73f1c3c4cf10fc4ff1
noncomputable def c2336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2336tll c2336tlr
noncomputable def c2336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338fc230383c20ff73fd3ff73c2
noncomputable def c2336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfce33383cecf380ff
noncomputable def c2336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2336trl c2336trr
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2336t⟩
theorem c2336tll_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tll.values = true := by
  decide +kernel
theorem c2336tlr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tlr.values = true := by
  decide +kernel
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2336tll c2336tlr (by decide +kernel) c2336tll_closed c2336tlr_closed
theorem c2336trl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trl.values = true := by
  decide +kernel
theorem c2336trr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336trr.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2336trl c2336trr (by decide +kernel) c2336trl_closed c2336trr_closed
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 16643991457
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce03fcc0e30f43c20338c3103c403c00c303003f0cf1
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 16643999457
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c230383ce03c4cf100c303003f0c3d
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 16643847477
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c0e0f380f100c303003f0cf1
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 16771847497
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c308c0233c7cf1f00803103c40fc00c3030c3f30f1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fff3b00330fc3cecf3bfc2cf08fc23038fce
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 17411847497
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2f0083c233c40f1c3c7cf130c40fcc3f003c00c3030c0f3c31
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc0ccfceff38c330f38ccef3380ceff08c0ec33b3ce
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 17731847497
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf08cf1f3c7c02c3f00f100c303003f30f1
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03330fc0ffcf38fceff08c0e0f3bfce
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 16643855537
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10f34cce
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 16643871537
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc0f00fcc3f03f03fc00f000c303033c003c
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccce0f38fce0f08c0e33c43f10f340ce
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 16643879537
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10f34cce
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 16643895537
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f03fcccf0ff0c0f00fc0fc30f033c033000c3030ccc33f0
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce3c38cce3f383cd0f083f103c4cf13fc4c0e
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 16643903537
noncomputable def c2347tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc03cf0cf3c003f0cc3c00cf0000c0c0300c3c0ccf0
noncomputable def c2347tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c300f00f3cc3cf03ff0ccfc00ff033fc33ff0
noncomputable def c2347tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2347tlll c2347tllr
noncomputable def c2347tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc00ff303fc30ff30cfcc03f0c0fc033f0ccfc
noncomputable def c2347tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f10c3c730f100fc73f3133ff00f310fcc400f1
noncomputable def c2347tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c2347tlrl c2347tlrr
noncomputable def c2347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2347tll c2347tlr
noncomputable def c2347trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c203f34cfcd0330803cd03fc43ff1cffc4c3cd
noncomputable def c2347trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccecfc3830cecc33b300e03f083fc20c0383f0e
noncomputable def c2347trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2347trll c2347trlr
noncomputable def c2347trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fceccf380fce33f38c3ce0f33b3cce00f3833ce
noncomputable def c2347trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc0cff03cfc00ff303fcccff
noncomputable def c2347trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2347trrl c2347trrr
noncomputable def c2347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2347trl c2347trr
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2347t⟩
theorem c2347tlll_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlll.values = true := by
  decide +kernel
theorem c2347tllr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tllr.values = true := by
  decide +kernel
theorem c2347tll_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2347tlll c2347tllr (by decide +kernel) c2347tlll_closed c2347tllr_closed
theorem c2347tlrl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlrl.values = true := by
  decide +kernel
theorem c2347tlrr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlrr.values = true := by
  decide +kernel
theorem c2347tlr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c2347tlrl c2347tlrr (by decide +kernel) c2347tlrl_closed c2347tlrr_closed
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2347tll c2347tlr (by decide +kernel) c2347tll_closed c2347tlr_closed
theorem c2347trll_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trll.values = true := by
  decide +kernel
theorem c2347trlr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trlr.values = true := by
  decide +kernel
theorem c2347trl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2347trll c2347trlr (by decide +kernel) c2347trll_closed c2347trlr_closed
theorem c2347trrl_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trrl.values = true := by
  decide +kernel
theorem c2347trrr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trrr.values = true := by
  decide +kernel
theorem c2347trr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2347trrl c2347trrr (by decide +kernel) c2347trrl_closed c2347trrr_closed
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2347trl c2347trr (by decide +kernel) c2347trl_closed c2347trr_closed
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 2) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 16643935537
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff00fcc3f0cfc0fc0ff000c303033c303c
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccce0f38fce0ff43c203c4cf10fc4c0e
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 16643943537
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c73fcc3f03fcf0c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff380ff0f38ccef338fce0f08ffdfff7cfdf0f4cfd0ff4c0e
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 16643951537
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10ff4cce
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 16643959537
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c73fcc3f03fc03c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffff380fff3fc3ce333bcce3038ffdfff43c2f038fce
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 16643975537
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10ff4cce
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 16643983537
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10ff4cce
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 16643991537
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f380ff0f08c0e33c43f10ff4cce
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 16643847557
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10ff33fc03c40fc00c3030c0f30fc
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce03fccce3fc43c230383ce
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 16643847577
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c0e0f380f100c303003f0cf1
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 17027847597
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff00f1c3f333c03f03fcc0f30f0cfc033000c3030ccc033c
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c3030ccc33f0ccce0f38c0e3fc43c23c38fce
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 17091847597
noncomputable def c2358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040000db48995db0000db31f6c51b46c401b0000db31f6c00036cc01b146d1b1176c0db46c47db036d1b10cf4000018000000000602cb4000018001b036d1b1176c51b46c4
noncomputable def c2358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1765800040e7d96000103800000653027d9746d2364067d1b48d90000da44c09f658db48d9019e36d236406780039a15d96000e685f6580039a15d9636d2365765d1b48d9
noncomputable def c2358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85674137) c2358tll c2358tlr
noncomputable def c2358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x67b68db52000c000de5d765b68db527d9601b6d48067806db527d96da36d480033691c3e000c01cf0facbb0073c2eb2ecda470b8cfb3691c2e33ec01cf0b9765806db52
noncomputable def c2358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2cbb368da6333ecda3698ccfb006da63000c01b698ecbb006da63000cda3698ccfb51b45b7000c36d1f1ccfb0db45b733ec000d6decbb0db45b7b2ed46d16dc00351b47c7
noncomputable def c2358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073854420407) c2358trl c2358trr
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070734) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28da0db46d1a01b40018000), (unpackWindows 7 3 5 0x67dacbb00cf7d96bb2c0030000), c2358t⟩
theorem c2358tll_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tll.values = true := by
  decide +kernel
theorem c2358tlr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tlr.values = true := by
  decide +kernel
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85674137) c2358tll c2358tlr (by decide +kernel) c2358tll_closed c2358tlr_closed
theorem c2358trl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358trl.values = true := by
  decide +kernel
theorem c2358trr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358trr.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073854420407) c2358trl c2358trr (by decide +kernel) c2358trl_closed c2358trr_closed
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070734) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 17347847597
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce303bc0ef3c40f133c43c233f00fcc3f303c00c3030f0f3cfc
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3fcfcf30fcffce0f38fce33cfff3
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 17667847597
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c43fccff00f1c0f00fc00c30300fc30fc
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f33fcc0ff0f38fce0f08c0e3338cf3
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 16711047217
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc00cfc2303b03f0f08c0233080f100c3031c3c73c2
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 16775047217
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc230080c2c3080f100c0031c0c70f1
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff003cf08fc2303803f
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 16839047217
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fc0033f08c0ec00c3c23008cc2c3c4030c0c40f1000b3c2
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 16903047217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff000cfc2303b0030f08c0233080f100c3031c3c73c2
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 17031095217
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008f0203370f133c70cdccc4f30c0c433000c0c30ccc00f1
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ff303c30f33fcf38f0e0f38fc20f0b3c2303b003
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 17031159217
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0fcc3ff0fffc2303b3c2f3083c23f0b003
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 17031175217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4ff10fc73f1c0f40f13fc30310fc003030c0cf0cfc30f1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f3f3b00303fc3ce3038ccecf08c0233083c23f0b3ce
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 17095055217
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20034c0233080f100c303130c70f1
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff0ce3f08c0e033b003
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
