import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1084M : Machine 4 := unpackMachine4 742141497
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e6ece327c239bcf8c9f0002201eb35239b80039f08e6e3e327c00088f8ccd40022ce33350055800018000000000602e9380001808e6e0001230008cf8ccd4
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000f4b4000338cd45000001e9c573748003e1d8e6e01f1894000000328100003d38a0639bb2739f08e6fc64e7c239b8e739f08e6f39ce7c0000719a281
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446923872752) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa00016380007195896002239f1994008b27c665002339f199411cb273e5d047339cf97411cf193e5d04723e3397411c8073e5d047239cf974008f19c665
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11cce7cbb30472000efac11cf19cbb3047239f2ecc11cb27cbb3000b3e32bab3748000383000a01eaae80028f8caea000ace32ba811c807cbb3
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16078998) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83414341) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf8c9f073e719c00f801ea739b2731ce7c64c039cf8c67183e300018000), (unpackWindows 6 3 5 0x11cc73700239ba40028000), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446923872752) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16078998) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83414341) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 806141497
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00dfc034000d030c400f10c034333c000c4303c000c0f030fc0f3f031
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf0f3fc3f80cfe3c0cc303e003fbf0320c33430320ccc8f0fe
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 870141497
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16450a040000e8a28100014450a0733c80749bc001a01d26f1b3c80749bc0000000ca05b3cd2c89bcccf28a226f0006d2c89bc001a8a226f00000000180014e000060271380001806cf28a226f333cd2c89bc
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xccf23a591340068e9644d6cf23a59135b3cd91444dccf34451134006d91444dccf36451134006d11444d036601d2d167998074b4500008a228d40028003a1d6ce2000e8773388003a1d00014b228d5b3cd11444d
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 476437) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9e663a3f31a799d90fcc603663a3f31a799d10fcc6000a01d1ea80d9d10fcc60367643f318000590f696cce20000e38000510f696000a0000e3a799a288a6503674b22996799d2c8a656ce20000e380000e8f696
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x279980038d39e663a5a28c0d980038d39e67645228e799d1148a30367645228c0d98e968a3cce201d1f6b338d2c87d26ce201d1f68002d2c87d26ce28a21f4b338a2887d26ce34b21f480d9d1148a3
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707299282) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58420922981) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d2d645288a0074a5908a200018000), (unpackWindows 9 3 5 0x66796cf33ccc0d9e6716ce200340028000), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 476437) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707299282) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58420922981) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1126141497
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf330f8f3e3f34c323cc80fe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 7718141597
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ffc0c3c3cf3f3000c3c300cc3cf0
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03f8c320c34ccd3f34f32
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 5286301217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334000d00c340c31000c0f030000c400f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c00c30ccc8303e0000c000f
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 5350301217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8030d0033430cd030c40331000c030303c0c000f1
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c030f0033c0ccf0000c00c30c3c8003e0c0f8000f
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 5542301217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f3403103c430dfcc3cf000c3c300cc3ff0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c3003c30f000c3033cc8c3e3cf80c3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 5926301217
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc310c0c40c31c30c70031000c0f030000c4c031
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032c0c3430cd0c0c8300dc03c4000dc0034030d
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f003cc000fc003c00330cccb33320c0fb0033
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333c0ccfc333cc0cfc0c3c00cfc033c30cf
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 5990301217
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0333c33320c0f800f3003c4030d000c0f030030c430cd
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 6310301217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c0f30fcc00f3cf803303c83f230f8333
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 7718301217
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8c323334fcd3cc80f1ffc0031fcc0030f0c0330f3c030d
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10470301217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3cf8c3e0cf80c33fc8f3233c8c320f34fcd0cc803e
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 10662301217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e030cf323f34c320cc8c3e
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 11110301217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccf323f34c320cc8c3e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 11430301217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf80f30fcc3f230c83323cc8c3e
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 11686301217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc340c31003c40cf13f3c0f3f0000c0f0303c3c0fff0
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c333e0fcf803030ccc83f320c33433cd0ff34303e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 11942301217
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e0c0cf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 12326301217
noncomputable def c1102tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d0c3c43cf1030340c31fcfc3fff0000c400f1
noncomputable def c1102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1102tll c1102tlr
noncomputable def c1102trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8ffcd0c0c83c320f334fccd0fc3430cd3c334f3cd
noncomputable def c1102trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3fcf803330033cfc3e0c0f8f03e0f0f8f33e
noncomputable def c1102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1102trl c1102trr
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1102t⟩
theorem c1102tll_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tll.values = true := by
  decide +kernel
theorem c1102tlr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tlr.values = true := by
  decide +kernel
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1102tll c1102tlr (by decide +kernel) c1102tll_closed c1102tlr_closed
theorem c1102trl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trl.values = true := by
  decide +kernel
theorem c1102trr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102trr.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1102trl c1102trr (by decide +kernel) c1102trl_closed c1102trr_closed
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 12646301217
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e0cccf323f34c3230f830d00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 12710301217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf83330fcc3f230c8f3203c8c3e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 16678301217
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30f8f3e30c8ccd3f34f3203c7ff000c7f3000c3c30f3c030d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 18086301217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cb30cdcc0cbc30df0034030d0c337fc31030c4fc313c0c400303c0c3c031fc0c400f1
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3fc0cff3f3fcf0fffccffc0fffc3fff03ffc30f303ffc00ff3320c0f8f0033c30c333f
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 18150301217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8333200c37c0cd0c334f331fccc4f030000c33030030c400f1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc333ffc3fc0cff3c30ff0c3f00f8303efc00ff03f
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 18726301217
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0c0cbf00d0c034f00d00c340c31003c40031000c0f030fc0c4000d
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3fc0cff0ccfc00ff3c3fcf0f30c0fcf0330ccc8303efc0cff03f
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
noncomputable def c1109M : Machine 4 := unpackMachine4 18790301217
noncomputable def c1109tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbf6faf7bcd5bdbfbdef35edea000f0b40028003c2d8dea000f0b5bdbebdef350001ef78a040000f0e2810001af78a06f5580001800000000060005580001800000000ca040000078715
noncomputable def c1109tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237eebdef5dedfbaf7bd74008ebdef5d8dfa3c6bd77b7e8f1af5dbb7baf7bd76fdb8078d5500223c6bd7411b8078d5500018d7bd140007bdef456f6e01e3556ede8f1af5d
noncomputable def c1109tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3288866877237) c1109tlll c1109tllr
noncomputable def c1109tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ed48000382edd20000e09bdbfbdef75eddbef7bdd411bfbdef75bf6fef7bdd411be35ef756f6f8d7bdd7b7efbdef5dbb7bef7bd7637efbdef5deddb8d7bdd6fdbe35ef75
noncomputable def c1109tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebde9fa8debaf7a7ea37ae35e9faedea3c6a7e8002e35e9faedeb8d7a7ea37a80789eaedea01e27a800280789ba8dea000163bb7a800058eedea000e78a37a8f1a9fa
noncomputable def c1109tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1109tlrl c1109tlrr
noncomputable def c1109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411589469) c1109tll c1109tlr
noncomputable def c1109trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b7e8000b9fedda001fa9c0007bd389700003c4e25c0006bd3897bb7a0002e7dbdb8000483bf6e000120fb7afbde9fa000bef7a7ea37afbde9faedda000120efdb800068f
noncomputable def c1109trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x237eebdebcfedfbaf7af3fb7ee35ebcf00238d7af3e37ee35ebcf0023af7af3fb7e8078bcf8dfa3c6af3c0088078bcfbf6e001fa9fb7e8003bcf8dfa01e2f3fb7e8f1abcf
noncomputable def c1109trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1914347486887) c1109trll c1109trlr
noncomputable def c1109trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bdbebd3ed7bf6faf4fb5efdbe353ed7046f8d4fb5dbdbe353ed7046faf4fb5c11b8f13ed76f6e3c4fb5dbdb8073ed78dfbef7af3fb7efbdebcfbf6e01cfb5efdb8f13ed7
noncomputable def c1109trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11bfbdeafbbf6fef7abec11bebdeafb046f8d7abeefdbe35eafbbf6faf7abeefdb8078aeb046e3c6abec11b8003ae36f6fef4fb5efdbfbd3ed7bf6e000eb8efdb8f1aafb
noncomputable def c1109trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 76231294679) c1109trrl c1109trrr
noncomputable def c1109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411588559) c1109trl c1109trr
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4087445580282) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ef7b5ef635e1e3401e00018000), (unpackWindows 12 3 5 0xedfb1bf6ededfb76f6e08dfb7ac6f50023dbb40028000), c1109t⟩
theorem c1109tlll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlll.values = true := by
  decide +kernel
theorem c1109tllr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tllr.values = true := by
  decide +kernel
theorem c1109tll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3288866877237) c1109tlll c1109tllr (by decide +kernel) c1109tlll_closed c1109tllr_closed
theorem c1109tlrl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlrl.values = true := by
  decide +kernel
theorem c1109tlrr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlrr.values = true := by
  decide +kernel
theorem c1109tlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1109tlrl c1109tlrr (by decide +kernel) c1109tlrl_closed c1109tlrr_closed
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411589469) c1109tll c1109tlr (by decide +kernel) c1109tll_closed c1109tlr_closed
theorem c1109trll_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trll.values = true := by
  decide +kernel
theorem c1109trlr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trlr.values = true := by
  decide +kernel
theorem c1109trl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1914347486887) c1109trll c1109trlr (by decide +kernel) c1109trll_closed c1109trlr_closed
theorem c1109trrl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trrl.values = true := by
  decide +kernel
theorem c1109trrr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trrr.values = true := by
  decide +kernel
theorem c1109trr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 76231294679) c1109trrl c1109trrr (by decide +kernel) c1109trrl_closed c1109trrr_closed
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411588559) c1109trl c1109trr (by decide +kernel) c1109trl_closed c1109trr_closed
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4087445580282) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 20518301297
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff100c34fccc030c400f13f3c003f0000c0f0303c3c0f0cc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff0cffcf3f0fcc8303e0c33433cd0ccc833fe
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 20518301377
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3f34c320fc430d3334f32
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 20518301497
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fff03ffccfc303e0c33433320cff80ff1030c400f13c3f000303c0c003f03f3f0030d
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 20518301577
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3f34c320fc430d3334f32
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 23206301217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333433103c430df3c3ff000c3c30fcc0031
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e3cf83c333c83f23f34c323cc8ff2
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 23334301217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fcc3e30c8f320fc8f3e
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 23462301217
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dffc003103c7f3000c3c300cc3cf0
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0f0c3f23f34c323cc8c3e
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 23526301217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333433103c430df3c3ff000c3c30fcc0031
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf3e0f0c0ff0fc8ff230c8f3233c8c3e
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 23590301217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf80c30f0c3f230c83323cc8c3e
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 23654301217
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f10c37cf000c3c30fcc3ff0
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c3030f0cc3e30c8f320fc8f3e
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 23846301217
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 24230301217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 24294301217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 24742301217
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff000c7f3000c3c300cc3cf0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0f0cf323334fcd30c8c3e
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 25510301217
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e0fcc3f23f34c323cc8c3e
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1315429297
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1f03c7f0cc003c40ff1f0fc330f000fc0f030000c300300c3c0f0cc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fef003fc33ecc0f8033e0cff8ff02ffc0bc3cdcc33403cd03c08303e
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 2595429297
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a898003ae0000c01d6b800098003ae06dda000d15117680754547166000eb8117680001806a340002aa0056800018000000000601c5300001802dda00006001768003454
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da3ad6f051768eb5bc1000a000f0d5c5b8003c356a2e000f0d5a87000050d438a000ee65a87000028143a601d6b81a8d0eb5ae00000000ca040000eb5b99
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219078470368) c1126tll c1126tlr
noncomputable def c1126trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2659a870eb899600003ae0c08002800068e716e0001a3aed40015be9bb515ad6fa6ed40075c4d000001d71350e28075c4d6a1c3ad71350e28000302
noncomputable def c1126trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb500001c3eed400037576a2e3ad5b590e280789debb5001e2779a8b80006d6002e01d5b5aed4000ad3a45da3ae2089b768eb8822bb515ae34eaedb80756d6
noncomputable def c1126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100544514082) c1126trl c1126trr
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887250897857) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d6a01d40018000), (unpackWindows 12 3 5 0xbb6ed45dc5b80176a1cdbb517682edbb5087140028000), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219078470368) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126trl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trl.values = true := by
  decide +kernel
theorem c1126trr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126trr.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100544514082) c1126trl c1126trr (by decide +kernel) c1126trl_closed c1126trr_closed
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887250897857) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 3875429297
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33303f0f0fc330f0000c0f0300c3c003f0
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334fff1fffc70ff1003c700f103fc7cff1
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0b0f02f3c0b000200f3703cdf0f340f02
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f33fefcffbc33e0c0f8033ec0cf833fe
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 7715429297
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffbc00f0c0f803cd03c08033e03fc4f0cc003c430f0000c0f03000fc030cd
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 10275429297
noncomputable def c1129tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x5db8f3707e16e3cdc001836e35065f003b1b0fbc00ec6c7e40004ca2f900013280000000c0052400030065f0000c0003400db40
noncomputable def c1129tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe40dba700f9e3ce3a86778f38ea1f9036e9c03e70db8ea19dc36e3a8017ce3cdc1f8738f370be1ce3cdc001a3ce3a8
noncomputable def c1129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204106953584) c1129tlll c1129tllr
noncomputable def c1129tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xce33c66f8400dbd00000031404001b8cf1965fce3b330fbf38ecccbe48f3a70197db8eccc3ef6e3b331f8400dbd0
noncomputable def c1129tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x3ef013664597e3cea853ef8f3aa1597c04d991bd9003d1f597c36ea850000db50d40023cea5d7d9003d1f4fbc36ea85
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335597605) c1129tlrl c1129tlrr
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135597451712) c1129tll c1129tlr
noncomputable def c1129trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1b50602000cea180af65b8dcdd7d9ce37376f6738dcdd00f6e3727403f38dc9d3ef6e9664597f3a59913efce96645f65b8dcdd
noncomputable def c1129trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbd96eaddf997c3d21663ef0f48599f65bab77ebd90007d3997e3721660000d0345800237173e7d90007d38fbe372166
noncomputable def c1129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335546638) c1129trll c1129trlr
noncomputable def c1129trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x65f6f092caf663cdfa665f00a92c8fbc02a4b27d90db7e9af6436dfa6bd9ceaddf803c36ef8e00f8f3be39f663cdfa6
noncomputable def c1129trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbec8f3c23dfb036f08fbec0dbc23dfb23cf08f00fcea9ef9fb0000a0f65fcf092c8fbf3c24b200f6ea9efafb0000a0f
noncomputable def c1129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67607733426) c1129trrl c1129trrr
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 134875887486) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 109483547025) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x8f3ce36e30db003000), (unpackWindows 7 2 6 0x3ef65fbd97d900f005000), c1129t⟩
theorem c1129tlll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlll.values = true := by
  decide +kernel
theorem c1129tllr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tllr.values = true := by
  decide +kernel
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204106953584) c1129tlll c1129tllr (by decide +kernel) c1129tlll_closed c1129tllr_closed
theorem c1129tlrl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlrl.values = true := by
  decide +kernel
theorem c1129tlrr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlrr.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335597605) c1129tlrl c1129tlrr (by decide +kernel) c1129tlrl_closed c1129tlrr_closed
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135597451712) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trll.values = true := by
  decide +kernel
theorem c1129trlr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trlr.values = true := by
  decide +kernel
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335546638) c1129trll c1129trlr (by decide +kernel) c1129trll_closed c1129trlr_closed
theorem c1129trrl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trrl.values = true := by
  decide +kernel
theorem c1129trrr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trrr.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67607733426) c1129trrl c1129trrr (by decide +kernel) c1129trrl_closed c1129trrr_closed
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 134875887486) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 109483547025) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 15395429297
noncomputable def c1130tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6ddb000075ae06a1f300075ae00000600075ae00001300003ae043cb300003ae005db000075ae0bb6ed00003454bb51b00003aa8002ed00003454000ad00000180000000000018043ca600000180796ed00000180bb6ed00eb5454
noncomputable def c1130tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x75c4d6a1e500075c4d002edad6b5bc1002ed00eb5bc1bb6ed00eb5bc1bb6edad6b5bc10000500003c356a1e500003b990000000eb5b99bb50f0000028105db01d6b5ae06ddb01d6b5ae0000000000328143cb700003c35
noncomputable def c1130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3295352327985888) c1130tll c1130tlr
noncomputable def c1130trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xbb6ed00eb8822002edad6b8822bb50f00eb899643cb70000068e0000000078996002ed00eb88220000000eb83026dda81d6b5c6d6a1e5000003026dda800075c6dbb50f0000355505da800075c6d05da81d6b5c6d000050000068e
noncomputable def c1130trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6dda80000078f6dda8000757d76a1e5000789de05db71d6b56d66ddb71d6b56d605da80000078f00017000756d605db7000756d605da81d6b8dbe05da80006adbe6dda80006adbe6dda81d6b8dbe6ddb7000756d6
noncomputable def c1130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3297356676827170) c1130trl c1130trr
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3295300788378701) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1d6b500eb5000750000300000), (unpackWindows 12 4 5 0x6ddb705db743cb700017bb50fbb6ed002ed6dda805da86a1e50000500000), c1130t⟩
theorem c1130tll_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tll.values = true := by
  decide +kernel
theorem c1130tlr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tlr.values = true := by
  decide +kernel
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3295352327985888) c1130tll c1130tlr (by decide +kernel) c1130tll_closed c1130tlr_closed
theorem c1130trl_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130trl.values = true := by
  decide +kernel
theorem c1130trr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130trr.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3297356676827170) c1130trl c1130trr (by decide +kernel) c1130trl_closed c1130trr_closed
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 3) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3295300788378701) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 16675429297
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10d880039d85a32000e761755800344c5d5601cd13000880039d843560000601b558000180000000006010d3000018001560000600155800344c
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1558e73ab95d5639ceae40028003b2d5a1a000ecb50da8003b2d0000000ca056868003a99aadc01ce76168c80739d8aadc39ce7600000e73a99
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805779928) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10da800058e000001da2580000e76302000a0001639686800058eaad001ced96ab40e73b655d5739ceae40000073b455a1a01ced156868000302
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ab4000068faad0000db3eaba80735ceaaea39cd73968680768d6aad001db2daab40e76cb65d5639d9c88155ce767225d5739d9c8800a80735ce
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91685873442) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91752970937) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 9 3 5 0x21b5aaea0055686aeab055755a00028000), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805779928) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91685873442) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91752970937) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 20515429297
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13ff3000f13c3303ff03ffc0f3cc3cfc003f00cfc030f0000c0f0303c3c00ff0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fffcffff00fc33fe0fffbc0ff00cf80f020c0f80fcd00f3433cd0ff340f3e
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 21795429297
noncomputable def c1133tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b6400f7783f1003b9b005f597570017de5d5c003400db400000000c005240003009d30000c0001836e550
noncomputable def c1133tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xfc7796ed49ebd65bb50fc7596ed49ebde5bb50fa43de5889e19759620fa65d65889e10f7962001a5d65b0
noncomputable def c1133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 212131182456) c1133tlll c1133tllr
noncomputable def c1133tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x36d4350006e53c64003594f1900500340971677975e0ad9d65d7831675975e0ad9de5d78000000c501
noncomputable def c1133tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc67d65e214fc43de265ae7d65e214fc65d6265c6700379340025d6c5d9eb97589967ac3de265
noncomputable def c1133tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187300896333) c1133tlrl c1133tlrr
noncomputable def c1133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170389466844) c1133tll c1133tlr
noncomputable def c1133trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xfc77ce7b99ebd739ee4fc75ce7b99ebdf39ee67ac02e7b9c67de5e21403f595ca500fde57294fc402e7b9
noncomputable def c1133trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x27ac37999e00095c5cf803c36f19600f975c65ab9c00132e000d6c180801400090e0000d0345b19c00132e
noncomputable def c1133trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 28640770) c1133trll c1133trlr
noncomputable def c1133trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2b9e5d6bcec67de286b803f58a9c600fde2a71b19f58a1ae9eb9786678fc65e199eae7d6286bab9f78a1ae
noncomputable def c1133trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc6e0f7ce5f1ba5d7397aee0f7ce5f1b8000b0fae70f7af3b19c3debceaee0002c3ebba5d7397
noncomputable def c1133trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213110320078) c1133trrl c1133trrr
noncomputable def c1133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 67716487582) c1133trl c1133trr
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187359131781) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xf7975de5d650db003000), (unpackWindows 7 2 6 0x3f19ebc67ae700f005000), c1133t⟩
theorem c1133tlll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlll.values = true := by
  decide +kernel
theorem c1133tllr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tllr.values = true := by
  decide +kernel
theorem c1133tll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 212131182456) c1133tlll c1133tllr (by decide +kernel) c1133tlll_closed c1133tllr_closed
theorem c1133tlrl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlrl.values = true := by
  decide +kernel
theorem c1133tlrr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlrr.values = true := by
  decide +kernel
theorem c1133tlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187300896333) c1133tlrl c1133tlrr (by decide +kernel) c1133tlrl_closed c1133tlrr_closed
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170389466844) c1133tll c1133tlr (by decide +kernel) c1133tll_closed c1133tlr_closed
theorem c1133trll_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trll.values = true := by
  decide +kernel
theorem c1133trlr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trlr.values = true := by
  decide +kernel
theorem c1133trl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 28640770) c1133trll c1133trlr (by decide +kernel) c1133trll_closed c1133trlr_closed
theorem c1133trrl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trrl.values = true := by
  decide +kernel
theorem c1133trrr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trrr.values = true := by
  decide +kernel
theorem c1133trr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213110320078) c1133trrl c1133trrr (by decide +kernel) c1133trrl_closed c1133trrr_closed
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 67716487582) c1133trl c1133trr (by decide +kernel) c1133trl_closed c1133trr_closed
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187359131781) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 2595429397
noncomputable def c1134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3c0c0fc33f03fc30f033c3c3000c303003c3cf0
noncomputable def c1134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff133343f1cfc4ff1c3c4cf1ff3303103c7cf1
noncomputable def c1134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1134tll c1134tlr
noncomputable def c1134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fb3023c0bf02ff34c020f373cd3f34302
noncomputable def c1134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fffe303fc0f33fbcfeccf8f3efcf8ffe
noncomputable def c1134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1134trl c1134trr
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134tll_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tll.values = true := by
  decide +kernel
theorem c1134tlr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tlr.values = true := by
  decide +kernel
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1134tll c1134tlr (by decide +kernel) c1134tll_closed c1134tlr_closed
theorem c1134trl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trl.values = true := by
  decide +kernel
theorem c1134trr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134trr.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1134trl c1134trr (by decide +kernel) c1134trl_closed c1134trr_closed
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 8995429397
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccf030ff0ffc3f0cf3c00f033c033000c3c30fcc03f0
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33f833e3cf8ffe0c08fcd0008ccd0fc400d0f34c3e
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 15395429397
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c3030f0c0cf0
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c43f1ffc40f1f333fccf0c4cf1
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbc020f34fcdff34302
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffffe33fbcfe3ff8c3f
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 2595429497
noncomputable def c1137tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa6c0034250003c0034250183c0034250006c0034250222c00006004a7c0000600000000006000a1800006000a2c00006006ec80002620
noncomputable def c1137tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4a7c0036e844ac50a94e7022c5fa94e704ac5fa94e700019fa952606e59fa952606e581a1526000190a952606e590a9526022c50a94e70
noncomputable def c1137tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6469800544) c1137tllll c1137tlllr
noncomputable def c1137tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4aed3bf6ea44aec1a16ea44a7d3bf6ea422ed3bf6ea46f054a77e884a7c1a16ea44aec0036e84006d4a77e880a6d4a77e8822ec1a16ea4
noncomputable def c1137tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x3ead3bf52d000193bf52d0003d3bf52d0183d3bf52d03eac1a152d000181a152d0003c1a152d0183c1a152d076ac1a152d0
noncomputable def c1137tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7628935873208) c1137tllrl c1137tllrr
noncomputable def c1137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2399813201540) c1137tlll c1137tllr
noncomputable def c1137tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1400322196e300000a0100000030a016ef0000100d6ec93bf5ae04a7d4a76efc6ec81a15ae06ec90a95ae06ec9fa95ae022ed4a76efc
noncomputable def c1137tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x10a9303d0a44003282d00001a1303d6e301a1303d0014003282d1814003282d00010a9221900014a922190001fa922190044003282d
noncomputable def c1137tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1654636356121) c1137tlrll c1137tlrlr
noncomputable def c1137tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x13bf686d00001a1686d00141a1686d18141a1686d76dd0a94a593edd4a94a590001fa9303d6e31fa9303d3edd0a94a5976dd4a94a59
noncomputable def c1137tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4aed0a938ad6ef13bf70a54a7d0a938ad22ed0a938ad6ef1fa9709d18153bf686d6e940035c7d6ef10a9709d6ef01a170a5
noncomputable def c1137tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5700020333) c1137tlrrl c1137tlrrr
noncomputable def c1137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7572306866237) c1137tlrl c1137tlrr
noncomputable def c1137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8155400458960) c1137tll c1137tlr
noncomputable def c1137trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x3edd4ad4ac976dc0134ac93edd0ad4ac976dd0ad4ac90a454a744c56e954a744c522edfa938ad4aedfa938ad00454a744c53edc0134ac9
noncomputable def c1137trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x10b40c0218140000c0200010980c0200014980c0276dc1a169053edd3bf69053eddfad4ac976ddfad4ac93edc1a1690576dd3bf6905
noncomputable def c1137trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8168300956361) c1137trlll c1137trllr
noncomputable def c1137trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76dd0982c320001fb41e166e31fb41e163edd0982c326e301941e1600010b41e160014000160e0a44000160e00001941e166e310b41e16
noncomputable def c1137trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x6e9549c627e00153a2364618153a236466e940003e4e1814194364676dd4982c32000019436460014194364600013a23646
noncomputable def c1137trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4320008875058) c1137trlrl c1137trlrr
noncomputable def c1137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 531893250) c1137trll c1137trlr
noncomputable def c1137trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x453bf76a66e950a976a60045fa976a66e95fa976a600441a176a66e941a176a676dd3a282963edc1ae829676dc1ae829600450a976a6
noncomputable def c1137trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4aedfb456de4aed0b456de4a7dfb456de22edfb456de4a7d0b456de6e950a93eb66e95fa93eb66e953bf3eb622ed0b456de
noncomputable def c1137trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7598898233014) c1137trrll c1137trrlr
noncomputable def c1137trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76ddfb864f23edd4b864f276dd4b864f23eddfb864f276dc00864f23edd0b864f20a4549c62ee6e9549c62ee3edc00864f276dd0b864f2
noncomputable def c1137trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x76dd4a778ff3eddfa9789f76ddfa9789f3edd4a778ff3edd0a9789f76dc000180f3edc003788776dc003788776dd0a9789f
noncomputable def c1137trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4319663364111) c1137trrrl c1137trrrr
noncomputable def c1137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 18599404270) c1137trrl c1137trrr
noncomputable def c1137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4319992775318) c1137trl c1137trr
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5119058458797) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 7 0x13bf7ea50a9529c1a1000c000), (unpackWindows 12 2 7 0x4aec8bb76dcfb76e9529f0a440116e306050014000), c1137t⟩
theorem c1137tllll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllll.values = true := by
  decide +kernel
theorem c1137tlllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlllr.values = true := by
  decide +kernel
theorem c1137tlll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6469800544) c1137tllll c1137tlllr (by decide +kernel) c1137tllll_closed c1137tlllr_closed
theorem c1137tllrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllrl.values = true := by
  decide +kernel
theorem c1137tllrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllrr.values = true := by
  decide +kernel
theorem c1137tllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7628935873208) c1137tllrl c1137tllrr (by decide +kernel) c1137tllrl_closed c1137tllrr_closed
theorem c1137tll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2399813201540) c1137tlll c1137tllr (by decide +kernel) c1137tlll_closed c1137tllr_closed
theorem c1137tlrll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrll.values = true := by
  decide +kernel
theorem c1137tlrlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrlr.values = true := by
  decide +kernel
theorem c1137tlrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1654636356121) c1137tlrll c1137tlrlr (by decide +kernel) c1137tlrll_closed c1137tlrlr_closed
theorem c1137tlrrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrrl.values = true := by
  decide +kernel
theorem c1137tlrrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrrr.values = true := by
  decide +kernel
theorem c1137tlrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5700020333) c1137tlrrl c1137tlrrr (by decide +kernel) c1137tlrrl_closed c1137tlrrr_closed
theorem c1137tlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7572306866237) c1137tlrl c1137tlrr (by decide +kernel) c1137tlrl_closed c1137tlrr_closed
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8155400458960) c1137tll c1137tlr (by decide +kernel) c1137tll_closed c1137tlr_closed
theorem c1137trlll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlll.values = true := by
  decide +kernel
theorem c1137trllr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trllr.values = true := by
  decide +kernel
theorem c1137trll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8168300956361) c1137trlll c1137trllr (by decide +kernel) c1137trlll_closed c1137trllr_closed
theorem c1137trlrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlrl.values = true := by
  decide +kernel
theorem c1137trlrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlrr.values = true := by
  decide +kernel
theorem c1137trlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4320008875058) c1137trlrl c1137trlrr (by decide +kernel) c1137trlrl_closed c1137trlrr_closed
theorem c1137trl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 531893250) c1137trll c1137trlr (by decide +kernel) c1137trll_closed c1137trlr_closed
theorem c1137trrll_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrll.values = true := by
  decide +kernel
theorem c1137trrlr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrlr.values = true := by
  decide +kernel
theorem c1137trrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7598898233014) c1137trrll c1137trrlr (by decide +kernel) c1137trrll_closed c1137trrlr_closed
theorem c1137trrrl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrrl.values = true := by
  decide +kernel
theorem c1137trrrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrrr.values = true := by
  decide +kernel
theorem c1137trrr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4319663364111) c1137trrrl c1137trrrr (by decide +kernel) c1137trrrl_closed c1137trrrr_closed
theorem c1137trr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 18599404270) c1137trrl c1137trrr (by decide +kernel) c1137trrl_closed c1137trrr_closed
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4319992775318) c1137trl c1137trr (by decide +kernel) c1137trl_closed c1137trr_closed
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5119058458797) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 3875429497
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff1f03c7f0fc003c40ff1f0fc330f000fc0f030000c300300c3c0f0fc
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffbf00ff0cfb303e00cf833feffc080f023fc0bc3cdcc33403cdf0008303e
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 8995429497
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00f00cf833fe03c0830cd00f34303e03fc4f0fc003c430f0000c0f03000fc0f00d
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
