import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1265M : Machine 4 := unpackMachine4 9667063457
noncomputable def c1265tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d67b8eeb12ae9ee3bac4b3a7b8eeb11d69963bac44d6658eeb12759963bac40013b8eeb12ae9963bac49d660016b10004963bac4b3a60016b10000000018000120196a72ae98005ac44d660016b12ce9963bac4
noncomputable def c1265tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9d7002c76c6cec00b1db14d7002c76c40006e2cc25b3ac0001c5409a8003715abb002c76c6b3a80007154d5c0001435d3a8000715759c0000a05d69ee3bac4ab940000a0675700002810000000ca06aeb0000715
noncomputable def c1265tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704200153796) c1265tlll c1265tllr
noncomputable def c1265tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d5c58b31367576e3bb45759db8eed15d67163bb454d5c58eed16757163bb454d5db8eed167570005b4575b11dc76c53570005b454d711dc76c400c4771db1abb11dc76c6cec4771db19d711dc76c5d670005b45
noncomputable def c1265tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3adb8b3136d3aee2cc4dabadb8b3135d3aee2cc4d759db8b313409aee2cc4dacebb8b31353576e2cc4dabac58b3136ceb162cc4dacea58b3135d67162cc4d026a58b3135d3a962cc4db4ea58b31367576e2cc4d
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703436729421) c1265tlrl c1265tlrr
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021856583089) c1265tll c1265tlr
noncomputable def c1265trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xacea00162ea75700058aa74ea00162e80000065382abad1dc5db6ceb477176d4d5c00162aab3ac77176d026b1dc5db5d3ac77176dabac02c5db5d3a80b176dacea02c5db6d3a80b176db3ac02c5db6d3ac77176d
noncomputable def c1265trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26bb8ee38a7576e3b8e2759db8ee3880006e3b8e2abac58ee38aceb163b8e24d5db8ee38ab3a963b8e2026a58ee389d3a963b8e29d5c58ee38aaeb00058bab3ac00162e9357163b8e2759c58ee38ad3a963b8e2
noncomputable def c1265trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108079950010) c1265trll c1265trlr
noncomputable def c1265trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3ad1dc66eed3ac7719bbabad1dc66edd3ac7719bbb4ea02c66ec09ac7719bbaceb1dc66edd3a80b19bb00011dc520c09a80b19bbb3adb8ee38ab3aee3b8e2b4ebb8ee38aaeb6e3b8e20000329d20eb3a80b19bb
noncomputable def c1265trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x759d1dc676d35747719db9d5d1dc676e75700b19db75a71dc595d35700b19db759c02c676d359c771657aba71dc595ece9c77165775a602c595ece980b16574d6602c595e75980b165700131dc595e759c771657
noncomputable def c1265trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2948898428503) c1265trrl c1265trrr
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008683886818) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41474004845) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdc7658ee3b880b100ca00140018000), (unpackWindows 16 3 5 0xb3ad575ad3ad67574ea04d5d69ceb34d67674eae9bace9d5c9ab80048000), c1265t⟩
theorem c1265tlll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlll.values = true := by
  decide +kernel
theorem c1265tllr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tllr.values = true := by
  decide +kernel
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704200153796) c1265tlll c1265tllr (by decide +kernel) c1265tlll_closed c1265tllr_closed
theorem c1265tlrl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlrl.values = true := by
  decide +kernel
theorem c1265tlrr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlrr.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703436729421) c1265tlrl c1265tlrr (by decide +kernel) c1265tlrl_closed c1265tlrr_closed
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021856583089) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trll.values = true := by
  decide +kernel
theorem c1265trlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trlr.values = true := by
  decide +kernel
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108079950010) c1265trll c1265trlr (by decide +kernel) c1265trll_closed c1265trlr_closed
theorem c1265trrl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trrl.values = true := by
  decide +kernel
theorem c1265trrr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trrr.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2948898428503) c1265trrl c1265trrr (by decide +kernel) c1265trrl_closed c1265trrr_closed
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008683886818) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41474004845) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 12227063457
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffc33f3cfcfff0ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf37ccd0f370cdfc340cd333430dc037c0dcfc40f1c3c43f1003730d
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccccc3300cf033f0ccff20fcb3f233cbfcd03cb0f2f3cbff2
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3ff0fcc3cf0f0f3fc0fc03cc0fffcc3f3cfccff3003c30f
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 14787063457
noncomputable def c1267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1267tll c1267tlr
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tll_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tll.values = true := by
  decide +kernel
theorem c1267tlr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tlr.values = true := by
  decide +kernel
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1267tll c1267tlr (by decide +kernel) c1267tll_closed c1267tlr_closed
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 16067063457
noncomputable def c1268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ffc00c0cfcf3f3ffc
noncomputable def c1268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cdc037c0d0334ccd
noncomputable def c1268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1268tll c1268tlr
noncomputable def c1268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2ff340f2c3cbcf2
noncomputable def c1268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1268trl c1268trr
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tll_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tll.values = true := by
  decide +kernel
theorem c1268tlr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tlr.values = true := by
  decide +kernel
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1268tll c1268tlr (by decide +kernel) c1268tll_closed c1268tlr_closed
theorem c1268trl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trl.values = true := by
  decide +kernel
theorem c1268trr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268trr.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1268trl c1268trr (by decide +kernel) c1268trl_closed c1268trr_closed
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 18627063457
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f3f0ffc00c3c3033f3ffc
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cdcf370cdc037c0d0334ccd
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff2f0cc3f2c3c8cf2f3cb3f2
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff3f0ffcff
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 21187063457
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cdfc33433cdf0337f00d30334f0cdf003700f1c0037c031000c70031003c4f00d
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3c0fccc3f3f0fcb03f230fc803f3fc3cbc0f23c3cb00f2fcf3400f2303c803f2
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffffcf3ff33ffcc33fff3fcf0ff333fcff3f3ccfccf3f303fcc3ff3
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 22467063457
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003700f100037c031000c70031003c4f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcdf3f343fcdc3f37c3cd03f34cfcdc0f37f0cd00f3700cdfc03400cd3c334c3cd
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f3c0fccc3f3f0fcb03f230fc803f3fc3cbc0f23c3cb00f2fff3400f2303c803f2
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffffcf3ff33ffcc33fff3fcf0ff333fcff3f3ccfccf3f303fcc3ff3
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 25027063457
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1272tll c1272tlr
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff3cfccff30fffff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 713471457
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c8f0cdc00cbc00d003c4c00dfc034f0310cff300313c3f00030cc0f3f03cfc3f3f031
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc33f33c3cff0f3ccfccc0f33c33bf0ce0c33bc0f200fcbc00ecc33bc0f3
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 719871457
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc33700f10033700cdccff3f3fc000c030300cff000f1
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3f00380033c0fcbc3f20003b0033
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 726271457
noncomputable def c1275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc0cf0f3cfcf0f30fcc3c3000c0c300cc3c3c
noncomputable def c1275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0334ff1ffc7c0d03c4cf1fff3c31fcc7cf1
noncomputable def c1275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1275tll c1275tlr
noncomputable def c1275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3f2003b00ecccb0f2f337fcdc0c83f2
noncomputable def c1275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f3cf38fce333bcce0f3bfce
noncomputable def c1275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1275trl c1275trr
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275tll_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tll.values = true := by
  decide +kernel
theorem c1275tlr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tlr.values = true := by
  decide +kernel
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1275tll c1275tlr (by decide +kernel) c1275tll_closed c1275tlr_closed
theorem c1275trl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trl.values = true := by
  decide +kernel
theorem c1275trr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275trr.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1275trl c1275trr (by decide +kernel) c1275trl_closed c1275trr_closed
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 729471457
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc30c7c3133f3cfc00c3c3cfcf0ffc
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0c34f0dfc37ff1fcc40f1f3c7c0d
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b00ecc380cec3c83f2c0cb33203cb3f2
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcffcef33b3ce3f38cf3
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 735871457
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fcbc00e3c0cc00f1000c3f0300cff0f0cd
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 751871457
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0ff300fc8c03ef00f830cdcc33433fc000c0f030003c4f0cd
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 758271457
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33343f1f037c313ff3ffc03c4cfcffc3c3c0fc003033c3cf03fc03fc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333cfcf30ff8cfef3fb3fe03f83f2c0fbfcd0f34fcdc0cb0fe
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 761471457
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cdffc43f13fc7c0d33c7c3103c4cfc00c3c3c3ff3cf1
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fffb3fe3ff8cf3f3fb0fe33fb03ec0c83f203f83fe
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 1987079457
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc003c433fcccff0f3fcc0ff0c3fc000c3003000ff3c3fc
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2cc334f0cd303c7c0f10c337f0cd
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3ccfc8f3f2fcfc8cff3
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3003fc00f03f3fcfcf
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3267079457
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff003103c7cfc00c0c3033f0ffc
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3cdff37ccdf0340cdc3343cd
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c0cc3f3cfcfff20fcb3f23fc8033
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 5827079457
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2ff343f2c337c0d0337ccd03c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcf033ffc80330fcc00f
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8387079457
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c0ff33c33403f20003c00f100334f030000c030300cff030cd
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 12227079457
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f00fc8f03303fcc00f1000c3f0300cff0f0cd
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14787079457
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0334f0cdc03c400cdc033733fcfcff33030000c030300cff000f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff300fcb03f2f0fcbcff3
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 18627079457
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c4cfc00c0c30f0c3cfc
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbccd03370cd3337fcd
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c0ccc33f0cf3f3
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfff0ff0ff33fc3ff
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 21187079457
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf34f3cd03fc43ffc003c4f0cd3ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcffff0ffc03ff30ffc0fff303fc0ff3f00fc03f20ff34ffcd03fcbc0ff
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 713495457
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc7f313ff3c3103c4c3c3cf033000c0c303cc0cfc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f3ff343f2333b0cdf337f0df03730d03373cd
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 726295457
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ffcf0c7f310cf0f3c00c033030f0cfc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0fcc3f233383cefc37ccd3fc7ff1f037fcd
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 729495457
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4cfc00c0c3c3cf0ffc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cce3f3bccdf03430dfc37fcd
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 732695457
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f2fc37ccdff3430e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 758295457
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3c3103c4f3c33f0c3c00c03f00cf03fc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc8cfe0ffbccd3f37c0d3fc7ff13337fcd
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 761495457
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f13cf0cfc00c033030f0ffc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfe3ff83cdf037f0df337fcd
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 764695457
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3103c4cfc00c0c3c3cf0ffc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f2f037ccdff34cfe
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 707103457
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c83f2f334f0dfc37fcd30340f10034ffc00c0cfc00c7c0d
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 710311457
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc4ffc33f03fc03c43f0cfc00f000c3030c3c00fc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0fcc30e0038c0e3c38fcdff34ccd3037c0df3343f2
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 726311457
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4cfc00c033000f0ffc
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03383f2fc37ccdff34c0e
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 729511457
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x37c0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce00c83f2fc37ccdff34c0e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 732711457
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf0e3338fce0038c0eff340320fc830e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 742311457
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff343320fc83cdfc34ccdf334fcd
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ffbffe03cccfe0cf8f3efcfbcfe
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 758311457
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f0ffc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3e3cf83f2fc37ccdff3403e
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 761511457
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d03c7cf1ffc4ffcf0c4f3c00c0c3c33f3f31
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccf3e33f8ffe0cc83f2f3343cdff34c3e
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 764711457
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3eff343f23cfbc0dfc34ffc00c0cfc03c7ccd
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 3267119457
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03340f1c3c73f133f0ffc00c0cf03fc3031
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3303cf0f0fc8ff20f37fcd33c8333
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 9667119457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ffc03c400d33c0ff000c0c303cc0cfc
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3330fccc0fff343f20337ccd0f34033
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 12227119457
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34ffc03c7c0d33c0ff000c0c303cc0cfc
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3f3003cc0f0fc8033f3343cdff34333
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 14787119457
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3f330fc33fff343f2f3343cd3f34333
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 21187119457
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c43f13034cfc00c00f003f0ffc
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fc3f2fc37ccdff343f3
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 22467119457
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc340f1f034cfc00c0cf03fc0ffc
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc3f2f3343cdff34333
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 25027119457
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3ff343f230ffc0dfc34ffc00c0cfc03c7ccd
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 726335457
noncomputable def c1312tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0f0f3f3000c3c300cc3cf0
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1312tll c1312tlr
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfceff3bcce0fc8cce0f38ffd33f7cfdf0f7cf13fc7ff1fcf7ffd
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tll.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tlr.values = true := by
  decide +kernel
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 729535457
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f3fff43f2333bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 732735457
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31f3f0ffcfff3f31
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fc800e303bffd33f7cfd3ff4032
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 758335457
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffdf0f4cfdf3f7ffd
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 761535457
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 764735457
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfef3f7ffd0fcbcfe
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 726343457
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c7f3103c7f3c33f033c00c03303cf0ffc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd0fcbf3dffc7c3df3f4cce
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 729543457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c3d33c7cf13fc4331fcc4ffc00c0cfcf0c40f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f380f20fcbcfd3cf7f3dfff4cce
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 732743457
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f7ffdf0f7cf1ffc7f3dfcc4ffcf0c4f3c00c0c3c33f00f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce333bcceff3830e3c38c0e0fc800ef03bf0e
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 758343457
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfef3fbffdf3f4ffd0fcbc3df0c40f13ff003033f03fcfff0cfd
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 761543457
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff43fd3ff43f233f40f1f0f4ffc00c0cfcf0c7cfd
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 764743457
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3f83f233f83fef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 716751457
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03200fc800f13c3f700320cff0f031000c3303cfc0f3f031
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f303fccc0f3f03ccf0f3cc338f0cef003bf00e0c33bf0ce
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 2) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 719951457
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03303fcff00e00fcb300e300ccc0fdf03f433fc000c33030003c4f0fd
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 726351457
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff00f3c0fcf0ff3c3f0f0333c000c00f303c0f0f33c
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7fcf10cfc4f3f1fc3c40cf1ffcc400f13c3c4fcf1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33803f2fc03bff0e3f3f4f3fd3ffc7fff13c3f4fffd
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce3ff3bffce3cf3bf3ce3f33bfcce0cf380fce
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 732751457
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc80c32003c4f0fd3f3f4f0313f0c43c3c000c0303c0cff0f331
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff3fcc3830ce0f338fc0eff038f00e00038300efc038030e
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 742351457
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fc3f403f2fc0f800f1000c3f0300cff0f0fd
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 751951457
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03f2fc0fbf033003c4f0fd000c3f0300cff3f0fd
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 2) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 761551457
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcbf03e003c400300cff0f0fd
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 764751457
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8fffd00fc80ff2003c4f0fd000c033fc0fff0f3fd
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fff8fffeffffbf3fefc3f833fe3cff80ffe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 3267159457
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c7cfc00c3c3033f0ffc
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20ff73fdfff4cfdf0f40fdc3f7cfd
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f0cc3f3cfcfff20fcb3f23fc8c33
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf303fc0f333c3cf
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 5827159457
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c4cfc00c0c30f0c3cfc
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbcfd03f70fd33f7ffd
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcfff3003c3f300cf033f0cf3f3
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccff03c0cfc33c3cf
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 9667159457
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcff00ffc3f403f2fc0ccf03dfc0f433fc000c3f030003c4f0fd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 12227159457
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c000f000cc0ff30c03c00fd3c3f433fc000c03030003c403f2
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 2) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 14787159457
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03ffc3f403f203fcc00f1000c3f0300cff0f0fd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 2) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 18627159457
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfff0cfffd0fc83f333f40f1f0f4cfc00c3c303ff3cfd
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 21187159457
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ffc03c7cfc00c3c3033f0ffc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc33f3f7ffd0fc83f3
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 22467159457
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc33fff43f20fcfcfdf0f4cfd3ff0030f0c0cfc03c4ffd
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 25027159457
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 707175457
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f7ffd0fc80f100c0cfc3ff3c3d
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 707183457
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20fccffdf3f43fdfff43f1f0f4ffc00c0cfc03c4cfd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 726391457
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4cfc00c03300cf0ffc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f383f2fcf7cfdfff4cce
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 729591457
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fcbffd03c8ccefcf7c3d0cf4ffc00c0cfc03c7cfd
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 732791457
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f2fcf7cfdfff430e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 758391457
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43fc00c03f033f0ffc
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f2f3f4ffdfff4cfe
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 761591457
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f3fff43f233fbc3df3f4ffc00c0cfc03c43fd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 764791457
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc8cfe0ffbc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 5827199457
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfcbcfd03f70fdfff70f1fff00f1f3f003030c0cfc3ff3c3d
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03fff3003f3f300cc3f33fcc0cf
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 12227199457
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf40f1f0f4cfc00c0c303cc0ffc
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033f3f7ffd0fc83f3
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16067199457
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffd0fc83f303c7c3d00c0cfc3ff3cfd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 18627199457
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 21187199457
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc43fc00c03f033f0ffc
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f2f3f4ffdfff43f3
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 22467199457
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43f20fcfc3df3f4ffc00c0cfc03c43fd
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 25027199457
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fc83f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
