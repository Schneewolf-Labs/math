import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c90M : Machine 4 := unpackMachine4 142613437
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5839bb7433960e6edd0ce58002b740b96006add0ce5801ab7432ca0076894015839bb68285380001800000000060105380001802b1001da250b96000add0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339c815bcb10172356f2c59428003b1d0172056f2c4b9c815bcb10000000ca072ca000050d6522000e760ac40000281cb280000a058828003b1d
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685908896216) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19428000382000a000183b2ca0073745cb28000d53588280003822e73376f2c739ccddbcb1ce72356f2c4002cddbcb10173376f2c4ac40073745
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb960073a3bce5801ce8ec0560000403ce5800028af3960003a2b017239b99b8b9c8e6e66ece7200299b8b9c806a66ece7201a99bb39c8e6e66e
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797924435566) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797938400433) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x398e6e00d400280018000), (unpackWindows 12 3 5 0xce725ce405ce594ce585cb00561588650ac4140028000), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685908896216) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797924435566) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797938400433) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 142613457
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c00c733c00c3c300cf0f3c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef03bccd33c7cf13334c32
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 142613477
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c00c433c00c3c30f0f333c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2303bc323337ccd30c8cf2
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 142613497
noncomputable def c93tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc00330c0cc0fc300f0c33c30ff0c0cc303c0c3f0300c0c00030300c3c030cc0c3cc30
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33c0ccf3333c30cf0033cc0cf3c33c3c0f0f0f03f3c0f3300ccc33330fccc0fc3c
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c93tlll c93tllr
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c430f1cc3c700f1f0cc400f1f03c7cc31f00c70c31f3cf00f3cc3cf0cf3cc00c70331
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030d33037cc0df0037000d300370c0d3f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c93tll c93tlr
noncomputable def c93trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343ccdcf334cccd033370ccdf3334f0cd0c33730cd30337c30d0033700cdf0337f0cd
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00e0c03b300e0f3c830f2cc3cb3cf20ccc83c32cf0c830320cf3733cdcc0cb3332
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c93trll c93trlr
noncomputable def c93trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc303f300ffc03fc00cc003f000ccc033cc38330eccc38fc0e0f03b3c0eff03bf30e
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3ff30c33c3cf30fccc30f30cfcc3fc30f30c33c30fc0c3fcc0cc0c30c30cccc3
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  decide +kernel
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  decide +kernel
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  decide +kernel
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  decide +kernel
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 142613557
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30031c0cf0c33cf0cf0f030000c0c030f00c0033c
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf1033c70cf1333c4f0f1c03c430f1cc3c7f0f1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ecc33430320c03b000dcf3c4fcf1ff3c430cd
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 142613597
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1528d199ba92ab401d18f54828003a1d8a900000a040000003281000b4666ea40550e8cce894543a333a0aa400747940000000060105380001808a9001d1e50aa40000281
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd401d24ce37500749339454000100c0550e8fd2394543a3f48c05b8e8c566946e3a31598002800050ebaa4000e345482800038254a200014380550000403
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382902019645) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a300018000), (unpackWindows 13 3 5 0x4a37016f7549528c6ea2dd528a805545482a90a4140028000), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382902019645) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 142621217
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162f7bdf20b58bdef7c82d6201bdf200588def7c82d6237bdf20058c9f27b055e2000df200588df27b00000000060105380001800162f7c9ec0058806f7c8
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3df2615000127c98540003e4c2810000f931854aa400726152a900000a0400000032812d6327bdf20058be4f7c82d62f93df20000498c281
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23834064840) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2be4f945000af7c995405abdef945000b27be51405ac9ef945000a37be51405a8def94501543932e84002be4caa92aae01be514002bdef945
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ac9f28b20154000100c002bdf28b2016af7ca2c8002c9f28b22aae01ca2c80028df28b2520a0000e08002800050e000af9322c805a8df28b2
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22831638109) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420376349) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93e4f7c86f900727c9f27bdef78def00def9300018000), (unpackWindows 7 3 5 0x555c05a80aa2a90a4140028000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23834064840) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22831638109) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420376349) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 142629217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd00340f1c3c40cdffc3cf03fc3c3000c0c3033c0031
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3cc38c0e0c3b003ccc8c320cc8032cf34fcdc0c8f32
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1422637217
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3ccce30c8c0ec00f3f1c3c43f100c4030f0c00f003c4ccd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2702637217
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cc32303b00303c70f100c3c3000c4ccd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 5262637217
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fc00cc0e000c0c333370f1003403100c3c3003c4c32
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 7822637217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1567c1959a99aac000df040000003281520a000e074002c1959a9b3d43832a80aa4000028100000000601053800018001543832a81ea40000281
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cd401c2cccaa400706177a9001c185cb350070b33b3e638315580550000403000a0001439567800050e0166383155acf50000403
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038300018000), (unpackWindows 13 3 5 0x4d56b3e602cd567be6a2cd567a80553d482a90a4140028000), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 9102637217
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5dc6318d044f718c6340b7d8e318d0017638c634113d8e318d0067638c634113d80718d02df601c634159d80038d0000000006010538000180017601c634019d80718d0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab201c69b40028e31a6d00011a3b284002c68eba900111a3a6c4000468e615520a000e8740000003281067718c6340aa4000028100011a38a040550e8eca1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789676497104) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22638d36e805b8e34dba000a0001438aac8074dba000a38d36e805bc631a6d003318c69b4002c631a6d016e38c69b400c8e31a6d022718c69b54828000382
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15438d1d9c0004634767000118d1c5c004463474f000b18d1d7c05500004030001473100c05bc634dba000b18d36e8089c634dba003318d36e8aa40074717
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370339770) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36924758637) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 10 3 5 0xaac8019016e044c05515480010a4140028000), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789676497104) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370339770) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36924758637) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 10382637217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d160e9da65b46c3a763440560e9da658b3400022a58828003a1d66a2000e87405b0e9d8d10000000ca062cc8074eb82b100000a0751380001800000000060105380001802b3201d3ae22c9000050d
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb458002b52ed1600039538da34ed2ccc002d3b4b332da34ed2cce2cd00747470158000100cb6880746768da201d19d80560e8eca266a20000e08002800060eb4583a3b3a8ac40074717
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684298269570) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d3a01d00018000), (unpackWindows 12 3 5 0x8b3568d805b33518da25b46d1600ac2b10c4140028000), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684298269570) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 14222637217
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c430f0000c330303c0c330f0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3730cd00f34c0cd00fc703f130fc430cd
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cc0030cc0c30ce0c0c8300ecc03b30ce
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033fc0cff3f03c3c0ccf030fc0cc03f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15502637217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c3000c70f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff00330c8c0ef03833f
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 18062637217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f330c33fc00cc323038c03c0340f1c3c403100c3c30c0c4ccd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20622637217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c30031333c03cf0cf3c0f0f0033c030f0000c0f030cc3c30cf0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3433cdcc33403cdc0f3433f1ccfc703f1c03c403f130fc430cd
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0ccf033f338c00303c0cf0ce0f33830ce0c0c8300ecc33b3cce
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cffc33f03cff0f3f00cff033fcfc0cc03ff00fcc33f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 21902637217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdff3c7000dcf3c7ccf10f3c4fcf1c33c700f1033c70031000c0f030003c4ccf1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f00cfcc0c3f030f033f3000cf30efcc38330e0c0c8300eccc3bc003
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 24462677217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0e33f43fdcff70f103f403100c3c3003c70fd
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30ffc3f0f0f3c33f0c0ff
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 142693237
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00ccfd03c70f130c83cccf3000c00c3c300330031
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 142693437
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc323038cfd00c40f1c3c7cfd
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 142693457
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00f0f133f4c32cff003100c3c300ff00f1
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 2702701217
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f403d3fc7ff103f70f10fc403100c3c3003c73f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f0033f3bfcec03cc0e333bffdcff4ffd30cbcce
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 3982701217
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403100c0c30f0c00f1
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f380ce30c800e3038cce
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 5262701217
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f7ff133f43fdcfc70f10fc403100c3c3003c4ff1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cf000cfceff38cce30c8c0ef33b003
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 7822701217
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2f2bc02a900000a04002de4cbc001737932f00aad8072bc0000b2632f000028e4cbc0000000006010538000180000ac632f0005c8e4cbc0
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550eafda1000b2bbf2a400049977950001795de554828003a9d0000cbbde54aa40075795000177bca0400032ef28100012bbca040003197795
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2de5783e0173795e0f8002c99783e000a395e0f805c8e5783e000acbbe0f8aad807583e0154395dfb54828000382000a0001438002b19783e
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5832f265f2e60cbc997c0585e4c65f016001c997cb98007265f0160c63197c058498c65f0160c65e4fc058499793f56e0000e55c0580e4c65f
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014787) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748255205) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f2b8e57932ec65c03ab2f200e4cbbef260e4c9318c6300018000), (unpackWindows 7 3 5 0x556c05c80aa2a90a4140028000), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014787) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748255205) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 10382701217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdffc73f13fc4cfdc3c403103c7cf000c3c30ffc03f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f333bf32303bc32fff4c323ccbcce
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 11662701217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f4ff1ffc7cfd0fc40f1c3c403100c3c30c0c73f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cffc0fc033c0f00fc00cfceff38cce30c8c0ef338c03
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15502701217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd30f4ff1ffc40fd0fc40f1c3c403100c3c3030c73f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32303bffdcff4ffd30cbcce
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 16782701217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3fc7ff133f70f10fc403100c3c3003c73f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef338c323ff7ffd3038fce
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18062701217
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c3c3000c40f1
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c121tll c121tlr
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f300fc03ff38ccef338fcec00cc3f
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 20622701217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdcfc70f10fc4ff100c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c323038ffd0ff73fdfff7cce
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 21902701217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdffc73f13fc4cfdf3c70f133c403100c3c3003c43f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0ffc0e3338c323ff7ffd303bcce
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 24462701217
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c3c3000c70f1
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff1c0f4cfd
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c124tll c124tlr
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfc3330fcc3ff0ffcef338fcef03bffd30c8c0e333b003
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 3982709217
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0cfcf38c0e0f3800330cb0f133f403100c3c3003c400e
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 5262709217
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf000c3cecf3b00330cb0f133f403100c3c3003c4c0e
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 11662709217
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0c0cfc00c3cecf3830330cb0f133f403100c3c3003c4c0e
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15502709217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c3d33f7cfd30c40f100c3c3000c70f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf38fce033b0ce0f3bfce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 16782709217
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ff30383cecf3b0f133f403100c3c3003c4c32
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 18062709217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffce0f3b3ce3f3b003
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21902709217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4ff10fc73f1ffc70f133c403100c3c3003c7cf1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff3b003c0fc3cecf38cce303bc0ef338fce
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3982717217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80fdc3f4cfd00c40f100c0c30f0c30f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3f0c00f0f3c3c330380cec00f3c3
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 5262717217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003c003c00c0cf30cb0f133f403100c3c3003c4c0e
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 7822717217
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aac000def5482800389d000b16566a4aa40000281000000006010538000180015438b2a800000003281
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cd401bed8cb350071c332cd401bed6c0550000403520a0000e08002800050e016638b1558aa40071617
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657511028677) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b00018000), (unpackWindows 7 3 5 0x2ccb3500aa2a90a4140028000), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657511028677) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10382717217
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40fd03c70f1c3f4ff0ffc0cf000c3c30f3c0031
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0f0f3c33f0cf3230383323ff4c32cccb003
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 11662717217
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230383f1cfc4cfdc0c40f100c3c3000c70f1
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf0c0f3033f3b003300cf03
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16782717217
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0033038ccec0ff0f133f403100c3c3003c4c32
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 18062717217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc00fc03f0ffcff
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 20622717217
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30031003c73ff033fc03ff03ffc0f3f003fc033f0000c0f030ccfc30ff0
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffd00ff703fd30ff73ff10c3f4cff103fc70ff10ffc730fd
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3c3f0cffce0ff3b3fce3000c33ceccf3830320fff73ffd0c038f3ce
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff0ffc0fffc3ffc03ffc0ffcc0ff0ff0f3fc3f03fcc3ff
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21902717217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c3c3000c70f1
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdffc40fdc3f7cfd
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfcec00ccce30c8c0ef03bcce
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3f0ffc3c0fc3ff
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 143413257
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b00330cbcf10034c0ec3c403103c40cc00c3030c330cf1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3983365297
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003cc0effc403230c8cce
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 7823365297
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c00f303bcf130cbc0ec3c403103c40cc00c3030c330cf1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 10383365297
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328101540836e80002c21574c2a900000a04000420d71400000000600000420d1802a90001dc500004215714
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c210aaa000a0842aa80598210aaa000b0842aa8002820d50e000b06de6a54828000382000a0001438002c20d50e
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68825729) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550210837521c000207c05500108372cd400420dc059c20d55e00010841ae8002c2106ba016608355780550000403
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15d084215c0570210857001d084215c0074210837001c08420dc05542108372cd508420dc0070210857
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770143488055) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218249402) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x21080210002108341068000), (unpackWindows 5 3 5 0xb3015455200028000), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68825729) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770143488055) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218249402) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 23183365297
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281015408b6e80002c63574c2a900000a04000462d71400000000600000462d1802a90001dc500004635714
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c631aaa000a08c6aa80598231aaa000b18c6aa8002822d50e000b16de6a54828000382000a0001438002c62d50e
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5502318b7521c000227c05500118b72cd400462dc059c62d55e000118c5ae8002c6316ba016608b55780550000403
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15d18c635c05702318d7001d18c635c00746318b7001c08c62dc05546318b72cd518c62dc00702318d7
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770143623351) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218253498) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x23188231002318b41168000), (unpackWindows 5 3 5 0xb3015455200028000), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770143623351) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218253498) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 143373337
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c0034330e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 143381337
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf1c03c70031003c40cf1c0333c330003330330000c0033030cc00031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c3fcc3b330e3cc38c0030c03b000d0c0c8fcf10f3c73cf1ff3c4330e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 143397337
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1c03c70031003c40cf1c0333c330003330330000c0033030cc00031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c30000cf30efcc38c0030cc3830320c03bfcf1cf3c4fcf1c0037330e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 143413337
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc30cc3c330003300330000c0c030f00c30330
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c7f0f1033c730f1003c700f10c3c4f0f1
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ec003430320c038fcf1f33c43cf1cf3c7fcf1
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 143421337
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb79baea00550013774000a09baea005c826eba8000b09baea00005e137140000ebcdc500005e6e18000000000600000426e1802a90001dc5005500eeda0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32a60000a1d000a776f2a40003af02810000ebc20540004dd78150000000ca040004dc32810155784ddd00553af37742a900000a040005e10281
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795911206772) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb09b9438002de6e50e520a0000e08002800050e000a09b9438aa63af0a4d2a99375e9340553af4eb12e540053ac40555e14eb12a980002934002cdd7865
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x555e1363b0154ebcd8ec05500004032e54001d8ec055001363b2abaebc2748aaecdd79d2000b375e708aae80009d2caba000274805c80ee56e
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732891586) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817099441) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1375dd79de130026ebc2f37426e04dc03b80038000), (unpackWindows 6 3 5 0x5c972a015455200028000), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795911206772) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732891586) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817099441) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 143437337
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c33000cf30efcc3bc0030cc3830320c03bfcf1cf3c4fcf1c0037330e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 143453337
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0033033030cc3c330f00c03030000c30030300c00330
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7c0f10c3c730f1003c700f10033300ccc00c4c0f1
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd0c0cbfcf1c00f400fd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030ff30e3000fc0030cc3b330ecc038f00efc038f30e
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
