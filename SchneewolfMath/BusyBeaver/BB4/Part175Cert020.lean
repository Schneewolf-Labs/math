import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1140M : Machine 4 := unpackMachine4 10275429497
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc003f00cfc0f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f103fc430cd3c3f0f3fc0ffc0fff0fffc0fffc
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8303e3c0f8033e0ff34ffcd0cf34f3cd03f340f02
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc03ff0cffcf3c33fe03cf83f3e3fcf83ffe
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 14115429497
noncomputable def c1141tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x60db954319c00df48ce70037d2372c0003000000000c00524000300bcb0000c0003400db40
noncomputable def c1141tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc677e3e60005f98f570bf3003ddf0fc400ef6cbeb0df8d80fa63e6360beb8f98d8005df8f570
noncomputable def c1141tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67179635552) c1141tlll c1141tllr
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x8f5b1773dc00d22d0000db50d71bc00d22d000d653c6401400d025cef00348b400000c501bf37e3bf92fcf98efe43f17e3bf5319f98f980ce7e63e60001a3d65b03f1e63bf50001b94f19
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 221693671808) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xf8f5c65800237173e00f0dbc65801400090e0006d418080035b06020000d0345b1bf98e0adc6f7e382b73bdf8e0ad00f7e37296fcc37d89d3f18f96276fce3e589d00fe6372973bf98e0ad
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xcef8f9ce3f3bc37f38fc6f8f9ce3f3dc000b0fbf30d29f7b1bc000b0fc6f0dfce3f1bf962bcec6f7d8af3b3bdf62bce00f7d8a71afcc34a7be3f18e09efafce3827be00fe58a71b3bf962bce
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716294590) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716503709) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x8f98f5e637e30df0db003000), (unpackWindows 8 2 6 0xcf7bf33f1cefc6f00f005000), c1141t⟩
theorem c1141tlll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlll.values = true := by
  decide +kernel
theorem c1141tllr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tllr.values = true := by
  decide +kernel
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67179635552) c1141tlll c1141tllr (by decide +kernel) c1141tlll_closed c1141tllr_closed
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 221693671808) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716294590) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716503709) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 15395429497
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff00ffc0f3f000fc033f0fcfc030f03c3c0f030000c3c030fc0c3f0f0
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cdfc337f00dfc3c40ff10c337f031003c4f3fcfffc0f0fc3fff0f0f1
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e00cf8303efc0080f023c0f83fcd3ff37f3cd0cf34f3cd03f37ffcd
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff0fffbf03ffc3fcff3effcf80f3e3ccfbf33e0fcf833fe
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 2) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 16675429497
noncomputable def c1143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3e76e3d6160b719db8f5858003e70dbd6160beda400036d0000060036e350b719c36f58582dc49000003000003400036d000149000003000000000000c02d2c6000003002cf2400000c02d2d70000db40
noncomputable def c1143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xc6f9400dbd5e0fbe50db8f5780005f3d61cdc2fb69cf5873703ef9400dbd5e2fb696f5873700005e3d61cdc2dc6f0000ed6cb719e1cf5858003ef0000ed6c0005dbd61cdc2fb698f587370
noncomputable def c1143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4292941275488) c1143tlll c1143tllr
noncomputable def c1143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc501bed2c00033c6403efcf586dcc00fbe3d61b732dc6f8f586dccb71bf3d61b7300006d61ce3a800fbdbd61b732dc6f0036ed8c3ef975873d5e31be5d61cf578bed4c00db8ea2dc6f6f586dcc
noncomputable def c1143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xb71bc36f5625403ef6e3d5895bed2c00dba9740000d61cea5d00fbc36f5625400000036d4353efb436e37936d2cf0000d025000021ce33c6400050000d025bedc4000340971bed0db8de4d
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 230215449) c1143tlrl c1143tlrr
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 875095521817976) c1143tll c1143tlr
noncomputable def c1143trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31bedd61cdea5bed2c0000180b1bed0036dea5bedc73d617274fbed0036dea53efb758737a94000f8f585c9dbedc63d617274000f6f585c9d00fbe1cf56256dc6f873d5895bedc5bd617274000fcf585c9d
noncomputable def c1143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3f5873be3803ef0db7a5b6bed2c00d05cf80000d617173e0003c00dbbe38000000340d163efb436ea4cbad2cf0000090e000021cea180800050000090ebedc40000243b1bed0dba932e
noncomputable def c1143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 229967362) c1143trll c1143trlr
noncomputable def c1143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31bed003429c63efb7585ca71afb71cf5627bebedc63d589ef8000fcf5627be3efb400d0a718000f6f5627bebedc5bd589ef803ef8737a5b600fbdb8de96dadc6f6e37a5b6b71be1cde96d8000f8f5627be
noncomputable def c1143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3efb61cf5c61f1bed873d7187c6fb436f5c61cfbed6e3d7187c6fb5b8f5c61f1bed00000b0fc6fb40003c5befb71d61cefd6bedc400dbbf5afb710db8efd63efb400002c3cfbed0dbd7187
noncomputable def c1143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 875133243173318) c1143trrl c1143trrr
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 805319483041206) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 805321102416021) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x21cf56e3d436f5d61cc36e3cf5863d616f58400db0000c0000), (unpackWindows 10 3 6 0xbedc6dc6f00fbf1bed3efb6d2cf0003efb4b000140000), c1143t⟩
theorem c1143tlll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlll.values = true := by
  decide +kernel
theorem c1143tllr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tllr.values = true := by
  decide +kernel
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4292941275488) c1143tlll c1143tllr (by decide +kernel) c1143tlll_closed c1143tllr_closed
theorem c1143tlrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrl.values = true := by
  decide +kernel
theorem c1143tlrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlrr.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 230215449) c1143tlrl c1143tlrr (by decide +kernel) c1143tlrl_closed c1143tlrr_closed
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 875095521817976) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trll.values = true := by
  decide +kernel
theorem c1143trlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trlr.values = true := by
  decide +kernel
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 229967362) c1143trll c1143trlr (by decide +kernel) c1143trll_closed c1143trlr_closed
theorem c1143trrl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrl.values = true := by
  decide +kernel
theorem c1143trrr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trrr.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 875133243173318) c1143trrl c1143trrr (by decide +kernel) c1143trrl_closed c1143trrr_closed
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 805319483041206) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 805321102416021) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 20515429497
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffbf03f0c0f803cd03c08033e03fc4f0fc003c430f0000c0f03000fc030cd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21795429497
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f03cfc0f0f0000c0f0300c3c003f0
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3340ff10c334fffc3ffc0f0fc3cff000f1
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf80f020c0f83fcd0cf34f3cd03f34ffcd
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff0fffcffc3ffe03cf83f3e0cffbf03f
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 8995429597
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3ffcf0f0ff0ffc3f3cf3c00f033c033000c3c30fcc03f0
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33f833e3cf8ffe0c08fcd0008ccd0fc430d0f34c3e
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 99589297
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f10c33400f1f03c403f10c3c330f0000c300303c0c0f00c
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fef000c033ef0cf830fe3fc08303e00f37c3cd03c0b303e
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 163589297
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c00c4c031003c730f0000c0f0300c3c0f00c
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1148tll c1148tlr
noncomputable def c1148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0bcf020fc0b0f020c00b300203c08cf02
noncomputable def c1148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1148trl c1148trr
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148trl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trl.values = true := by
  decide +kernel
theorem c1148trr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trr.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1148trl c1148trr (by decide +kernel) c1148trl_closed c1148trr_closed
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 227589297
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1000c4c031003c730f0000c0f0300c3c0f00c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0233c0bcf020fc080f02c00083002cc00b0f02
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 291589297
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3403f1c0fc430cd3c03000f1000c0f0300c3c300f1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30fe0000f00030c0f8033e03c0b0f02f3c0b033e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 419589297
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fef000c303e00f340f0200cf800f100fc430f0000c0f0303c03030cd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 483589297
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3430cdcc334c3f1003c403f1f0fc4f031300c7c031cc3c000303c0c030f03c033f031
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0030c3fb30fe30cf8303e00cfbc33e3fc083f02cfc0bf002f0f37300203c0bff02
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 547589297
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33403cdf0fc403f130fc430cdf00c4f00c300c430f0000c0f030cc3c000f1
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbc003f0cf8033e30cf830fe3fc083f02cfc08f002f0f37300203c08303e
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 739589297
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033430cdf03c403f1f0fc730f03c030f030000c330300c3c000f1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3fbc03300cfbc33e0c3f8ff020c0f8f30200f37c3cd03c0b303e
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 803589297
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cd30fc400f100fc7c3f1f00c4f00c300c430f0000c0f030cc3c33031
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbc033f0cf8033e30cf830fe3fc083f02cfc08f002f0f37300203c08303e
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 867589297
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd00f37c3f100fc4c3f10c334f00c300c430f0000c0f030cc3c000f1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fef00cfc33e00cf8c33e0c3fb3f023fc080f02f0f3730020fc08303e
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 931589297
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf37c3cdf0fc430cdcc334f00c003c430f0000c0f030cc3c003f1
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cf30fef00cf303300cfbc33e3fc0bff020c0f830fe
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1187589297
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cdf0fc403f130fc7c00df00c4f00c300c430f0000c0f030cc3c000f1
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0330c3fb30fe30cf8303e00cfbc33e3fc083f02cfc08f002f0f37300203c08f0c2
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 163589497
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33403cdf0fc403f130fc430cdf00c4f03c300c430f0000c0f030cc3c000f1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbf003f0cf8033e30cf830feffc0b3f023fc080f02f0f3730020fc08303e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 227589497
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c00c4c031003c730f0000c0f0300c3c0f03c
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cd00f3703cd30f3430cdc0fc4c3f1f0fc730cd
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff02f3c083f02cfc0b0f020c00b300203c08cf02
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c30fecc3f8c33e0c0f8033ec0cfbc33e
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 291589497
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f3403f1c0fc430cd3c0f000f1000c0f0300c3c300f1
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c0003c000fc00300cfb033ec3c0bcf020c0f830fe
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 419589497
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fefc00c303e00f340f0200cf800f100fc430f0000c0f0303c0f030cd
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 483589497
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fbf0030c0f803cd03c08033e3c03400f100fc430f0000c0f0303c0f030cd
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 803589497
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0c33730cd30fc400f100fc7c3f1f00c4f03c300c430f0000c0f030cc3c3f031
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330c3fb30fe30cf8303e00cfbc33e3fc083f02cfc0bf002f0f37300203c0bff02
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 867589497
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cdcc33403cdf0fc403f130fc430cdf00c4f03c300c430f0000c0f030cc3c000f1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3fbf033f0cf8033e30cf830feffc0b3f023fc080f02cc00bf0020fc08303e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 931589497
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fefc0cc303e00f340f0200cf800f100fc430f0000c0f0303c0f030cd
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1187589497
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ccf0fefc3f8033e03c08303e0c3f830cd003c403f13c0f000303c0c030f0fc0f003cd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 99749297
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf02c0f34c3cdcc334c0f10c33403cd003c730f00c030f030000c300300c3c300f1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f8c00330cf8033ec0cf800fe0c0fb03c230f0b3f0233c083f0200f0b303e
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 163749297
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f370031003c430f0000c0f0300c03300f1
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033e33c0803c20c0080f02c3c0b03c2
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 227749297
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c033ec0cf800fe00f0b03c203c0b0f0233c08303e
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 291749297
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c00fe0000f00030c0f8033e33c0803c2c0f0b033e
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 419749297
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd003c400cd0c33430f0000c030303c0c0300c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c033e003f8003e03c0800c200f08303e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 483749297
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f343031003c430f0000c0f0300c03300f1
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033ef3c0803c23c0080f02c3c0b03c2
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 547749297
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3000c303e00cfb033e33c0803c20c0080f02c3c0b03c2
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 739749297
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c0b03cd00c0830cdc0334c0cd00f3700f10c03000f13c0c000300c0c330300c3c000cd
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cf033e003f8303e000fb003e00cf803c2c0308c0c233c08330203c0b0f020030b03c2
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 803749297
noncomputable def c1176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdcc0c400f1c03c730f0000c0f0300c3c0300c
noncomputable def c1176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00b0002f000bc3cd00f3703cd30f340002
noncomputable def c1176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1176tll c1176tlr
noncomputable def c1176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c23fc0803c2c0f083f02c3c08cf02f3c0b3f02
noncomputable def c1176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc00fec03f8c33e0c0f8033ec0cfbc33e
noncomputable def c1176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1176trl c1176trr
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1176t⟩
theorem c1176tll_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tll.values = true := by
  decide +kernel
theorem c1176tlr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tlr.values = true := by
  decide +kernel
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1176tll c1176tlr (by decide +kernel) c1176tll_closed c1176tlr_closed
theorem c1176trl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176trl.values = true := by
  decide +kernel
theorem c1176trr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176trr.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1176trl c1176trr (by decide +kernel) c1176trl_closed c1176trr_closed
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 867749297
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0020000b0002c0f3730cd00f34c3cdc03c4300c003c430f0000c0f030cc3c030cd
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033003fb00fec0cf8303e00cf8c33ec0f0b3f0200f08cf0203c0b0f020fc08c3c2
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 931749297
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0203c0b0f02c0f3730cd00f34c3cdc03c4300c003c430f0000c0f030cc3c030cd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033300cc00fec03fb3033c0cf8303e00cfb03c2cfc0803c230f08c33e
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1059749297
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe300cc303e03c0803c200cf800f10c33430f0000c0f0300c03003cd
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1187749297
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4300c003c4f030000c03030cc0c030f0
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c080302c0c0803cdc0334c0cd0c33703cd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf08c0c20c30800c203c0b0f0233c0b00c2
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cf033e003f8303e000fb003e300f8033e
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 7715749397
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f300f13c33ff03030cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f03f833e3cf83fe00f80c20f08fcd33343cd0c08c3e
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 163749497
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdf00c400f1c03c730f0000c0f0300c3c0303c
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00b00023000bc3cd00f3703cd30f340002
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c23fc0803c2c0f083f02c3c08cf02f3c0b3f02
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c00fec03f8c33e0c0f8033ec0cfbc33e
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 227749497
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c033ec0cf800fe00f0b03c203c0b0f02f3c08303e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 291749497
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf02c3c0830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c0003c000fc00300cfb033e00f0b03c20c0f800fe
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249602) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249602) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 419749497
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 483749497
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4300d0033430f0000c030303c0c0303c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f8033e003f803c200c080f0200308003e
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 547749497
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c00c303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 803749497
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xb00020c33403cdc0f37f031003c430f0000c0f0300c0f300f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3c0cc303e00cfb033ef3c0803c2fc0080f02c3c0b03c2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 867749497
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3c0cc303e00cfb033ef3c0803c2fc0080f02c3c0b03c2
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 931749497
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff03300cf803c20c0f800fe00f3400f10c33430f0000c0f0300c0f00f02
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 1123749497
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c0cc303e03c0803c200cf800f10c33430f0000c0f0300c0f003cd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 1187749497
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdfc0f000f10c334303c000c0f0300c3c0f03c
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c3fbf0fe3c0cc00fe00f08303e00cf830fe
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 7715749597
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf133f0ffc30f0ff0ffc0f3c33c0f30fcc3c3000c0c300cc3cf0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf03f833e3cf83fe00f80c20f08fcd33343cd0c08c3e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 99909257
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd00340f1c3c40cd0f3000c0330cf000c3c303fc0031
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f3c3030c003c00f0c30cf8f0230f8302c008c02cc0b33e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 99909277
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0030c0c0330cf000c0c30f0c0ff0
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd3f300f1c3c70cd
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ec0f8c3e0cf8f02c008302cc0803e
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0c003c3f83fecff80c3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 99909457
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc3ff000f0cf000c0c30f0c3cf0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf334c0d30c40f1c3c40cd
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3c0bf0200f83023f37fcdf00b302
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0ff3e0cfb33e3cfb003
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 99909477
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f003cf0f00fcf3c0ff000c3c3033c3ff0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdfff00f1c3c7ccd
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbc3e0cfb33e3c0bf02f008302cc08c3e
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0fffe33fbcfe3ffb003
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 99909597
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30cf80c30c08ccd0f34c3e0ff003c03f0cf000c3c303fc00f1
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 163909217
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd0008ccd00340cd0f3403103c4cf000c3c303fc30f1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3000f003c30cc3e0cfb30230083023c0b33e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 227909237
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030ff0ffc000cf0c0cf000c303030c3cf0
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1cf30fccc330ccc0f300f1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fb3023c0bf023f37fcdf3343cdcf34302
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fcf80fe0cfb33e3cf83fe
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 227909257
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c3330cf000c0c30f0c0ff0
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd03c70f1c0370cd
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1201tll c1201tlr
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0030ff8003030f33e30f833e3c08c020c0b30200f80fe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 227909277
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30c0c3330cf000c0c30f0c0ff0
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3cd0008ccdc3c40cdc3343cd
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1202tll c1202tlr
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0c0030ffb3fe030c0fe0cfb33ec0fb3023c0803e30fb0fe
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 227909297
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2c000830cd00f3703cd0c03000f1000c0f0300c3c300f1
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f0c00033000c03c300cfb033ec3c08cf020c0f800fe
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 227909337
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30ccc3033ff0003030cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f833e3cf83fe00f8fcd0c08ccd03c40cd0f34c3e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 227909357
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3003f800030c0f8000203c08033e0c33400f10003430f0000c0f0300c03003cd
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 227909377
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ccc3f300f133c0ff000c0c30f0c0c0c
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 227909437
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdfff00f1f3f3c3c33f0ffcffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f8f3efcf83fe30f830200f8fcdf3343cdff3433e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 227909457
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff030f0cfc33c3cf000c0c30f0c0ff0
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cd03c70f1f034ccd
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ecc08f02000bc020c0bf02
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c30ff80033cfbf3e03fb003
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 227909477
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cdfff00f1c3c4ccd
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cf8c3ef0f833e3c0bf02f008302cc0803e
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c3fff800303fbcfe0ffb003
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 227909497
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x2f000830cd00f3703cd0c0f000f1000c0f0300c3c300f1
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c0f0c0003c000cf00300cfb033ec3c0bcf020c0f800fe
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 227909537
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f03f03fc3c3000c0c3033c3c3c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c30ff80fe33f8ffe30f830200f8ccd0fc40cd0f3433e
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 227909557
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cfc3ff00f133c0ff000c0c30f0c0c3c
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 227909577
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334cfc3ff00f133c0ff000c0c30f0c0c3c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f83fe030cc3e0f3430200f833e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
