import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1766M : Machine 4 := unpackMachine4 20748701217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f2a281ad50004f36000000032810000f68ca075040013cd80000000060000065ed180000a004f3621540013cd8
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000103a08d0000382aa340000e0ab5a8279aa146a009e6a8750a8279aa1856a09e6a840540000382
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2594069) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x215a8013466ad5000035391a80013466d42a004d19b5040000d4e000a09e5ea80544f2fd362a3409e60fa1540000d4e
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad50001edaf5040007b6b8550001edaea8b000099f00013cbda5c05b000099f822c000267c0028007b23
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230987366) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777966606) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27900273cbf2f68000), (unpackWindows 11 3 5 0x546ab5ac2b5d42a8d42b5442a8d41002a00028000), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2594069) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230987366) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777966606) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 20748709217
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8dd85405982379a901551bc6f4000000032810000c8dca067350011bd0c4d40046f400028011bd0000000006000005d91ba02cd40046f415850011bd0
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e2ab008ddeca6ac0000382c2b00000e0800046ec3829ab008de6a4002de379a99ce608de6a713982379a9562608de6a40550000382
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771351607721) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dd9155e01671bc557b139801155e5626004557a6ac001155e2cd408df118b39801155ec4d400031195850000c4601551bb311a739801155e
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15850007a6301551bbe98cb350007a639cd4001e98f1350007a6300111bb227c0028007a2b0168000227e6aa000089fc2a8000227caaa02378bf
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98071555) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694286675014) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11bc6f1bb2200463760000), (unpackWindows 13 3 5 0x4d58562789ce73996730166ac2b1354e6a2cd402a80028000), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771351607721) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98071555) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694286675014) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 20748717217
noncomputable def c1768tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00c3c330f000fc0c0f0000c000f0c03c3c0f0
noncomputable def c1768tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1f0fc000f1c03c703f1
noncomputable def c1768tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c1768tlll c1768tllr
noncomputable def c1768tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff13cfc7f3f103fc4cff1
noncomputable def c1768tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c80032c00c8c3cdfffc403cdc0f37c3cd
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1768tlrl c1768tlrr
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1768tll c1768tlr
noncomputable def c1768trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c33b30ce3c338c0ce3003bc00e0c03bc0ce
noncomputable def c1768trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ccf03f3c0c0f03ccf38f3cefcf3b0f03
noncomputable def c1768trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1768trll c1768trlr
noncomputable def c1768trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30fc0c30c30f00c33fc0fff030030cc0c3
noncomputable def c1768trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fcc03f003fc003fc0f0cc3c3f0f0f003f
noncomputable def c1768trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1768trrl c1768trrr
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1768t⟩
theorem c1768tlll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlll.values = true := by
  decide +kernel
theorem c1768tllr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tllr.values = true := by
  decide +kernel
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c1768tlll c1768tllr (by decide +kernel) c1768tlll_closed c1768tllr_closed
theorem c1768tlrl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlrl.values = true := by
  decide +kernel
theorem c1768tlrr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlrr.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1768tlrl c1768tlrr (by decide +kernel) c1768tlrl_closed c1768tlrr_closed
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trll_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trll.values = true := by
  decide +kernel
theorem c1768trlr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trlr.values = true := by
  decide +kernel
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1768trll c1768trlr (by decide +kernel) c1768trll_closed c1768trlr_closed
theorem c1768trrl_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trrl.values = true := by
  decide +kernel
theorem c1768trrr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trrr.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1768trrl c1768trrr (by decide +kernel) c1768trrl_closed c1768trrr_closed
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 20748773217
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a2c0000e080540000382622c0000e0991881f58a12a1807d62850c881f58a18c6207d628400055632818c50003eb2000000032814310003eb2000000001800000faac600002800fac86450003eb2000001f5595
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c50001e56d0c4000795b6450001e56e289000079f01640001e7d889000079f000a001e48d918800f4562a18003d1590c8800f45664500002cf8002beab40e015007d58b90c40000b3e8c500002cfa318800f456
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ea003df558000), (unpackWindows 10 3 5 0x2318b231432254323143228431002a00028000), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 20748789217
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2376959cd40046f4000000032810000d8dca070e50011bd0000000006000005db1ba0000a0046f41d350011bd0
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143a6ac000038200011bb4e080550000382c3a608de6a5d3982379a99ce608de6a5cac0000382
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479350122921) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ddb155ec3a60045579d39801155e9ce6004557805546edc46c3940003119d350000c469cd40003119587001155e
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd4001e98f0e50007a6374d4001e98c00446ed89f0168000227dcaa000089f9aa8000227c0028007a2b
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98202627) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733367990070) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x237bb6200463768000), (unpackWindows 11 3 5 0x5562739ba73c3a6ac3a7353a6ac39402a80028000), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479350122921) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98202627) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733367990070) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 20748797217
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x177dca055850011bd00000000ca067350011bd00000000060000046efba0000a0046f431350011bd0
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000143a6ac0000382c2b00000e08aac02379a99ce608de6a713982379a9562608de6a40550000382
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2324117) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab0004557b139801155e56260045578002c6ef55e9cd4000311b1350000c465614000311a739801155e
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5614001e98e7350007a63c4d4001e98c0028007a2b0168000227e6aa000089fc2a8000227c00402377b7
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74372099) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819339326) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x46e00463778000), (unpackWindows 10 3 5 0xaac2b13c4e739cd585626a9cd402a80028000), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2324117) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74372099) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819339326) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 396661237
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c30c338c0c33003b0032300c8300e00c3400f100fc400f0000c0333000c300ccd
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 396709237
noncomputable def c1773tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6b554000fabd0001aad5e7abd003554000fabd0535aa000fabd06b5aa000fabd053554000fabd06a9aa000fabd00000d000faba8001aa000fabd000000000fa714000000000018000000bc0e81800000081ffa714035aa000fabd0
noncomputable def c1773tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd01ffa7640354d01ffa764535aa01ffa7646a9aa01ffa764035aa01ffa7646b5aa01ffa7645355401ffabd06b55401ffabd06b5aad5e7abd0035aad5e7abd0535aad5e7abd00355401ffabd0001aa01ffa764
noncomputable def c1773tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1875401058528208) c1773tllll c1773tlllr
noncomputable def c1773tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9adbcffa764035adbcffa7646b54dbcffa7640354dbcffa7645354dbcffa764001adbcffa764535ad01ffa7646b5ad01ffa7646a9ad01ffa7646b54d01ffa764001ad01ffa764035ad01ffa7640000dbcffa764
noncomputable def c1773tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9ae000ffee8035ae000ffee86b54e000ffee80354e000ffee85354e000ffee8001ae000ffee8535aa3fffa7646b5aa3fffa7646a9aa3fffa7646b5adbcffa764001aa3fffa764035aa3fffa7640000e00007ee8
noncomputable def c1773tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466395200038756) c1773tllrl c1773tllrr
noncomputable def c1773tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1465979745838948) c1773tlll c1773tllr
noncomputable def c1773tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x81d032810000d01f57ca96b54e01fffee80354e01fffee85354e01fffee80000000003281035aed5e7fee8535aed5e7fee8001aed5e7fee86b5ae000ffee80000ebc0ffee86a9aed5e7fee86b5aed5e7fee8
noncomputable def c1773tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1adbcf57ca96a9adbcf57ca95354dbcf57ca90000dbcf57ca90354dbcf57ca96b54dbcf57ca9035ad01f57ca9535ad01f57ca9001ad01f57ca95354d01f57ca96b54d01f57ca96a9ad01f57ca96b5ad01f57ca9
noncomputable def c1773tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 58604861619369) c1773tlrll c1773tlrlr
noncomputable def c1773tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5354d01ffd6b96b54d01ffd6b90000d01ffd6b9535aa01ffd6b96b5aa01ffd6b90354d01ffd6b9001aa01ffd6b96a9aa01ffd6b90000001f57835535adbcf57ca96b5adbcf57ca900000000fd6b9035aa01ffd6b9
noncomputable def c1773tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35adbcffd6b9535adbcffd6b9001adbcffd6b95354dbcffd6b96b54dbcffd6b96a9adbcffd6b90000081ffd6b90000dbcffd6b9535ad01ffd6b96a9ad01ffd6b9035ad01ffd6b96b5ad01ffd6b90354dbcffd6b9
noncomputable def c1773tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1842574513849) c1773tlrrl c1773tlrrr
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59020315819177) c1773tlrl c1773tlrr
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466396325183208) c1773tll c1773tlr
noncomputable def c1773trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x35aa3ff57cd1535aa3ff57cd1001aa3ff57cd1535aa01f57cd16b5aa01f57cd16a9aa3ff57cd16a9aa01f57cd16b5aa3fffd6b9001aa01f57cd1035aa3fffd6b9001aa3fffd6b96a9aa3fffd6b9535aa3fffd6b9035aa01f57cd1
noncomputable def c1773trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35543eaf0a1e000aad5e07fa26b55400000a1e001aa00000a1e5355400000a1e6aa9400000a1e000003eaf0382000050000050e6aa9400000382000aa000003820355400000382552940000038200005bc0e850e
noncomputable def c1773trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888592682384593) c1773trlll c1773trllr
noncomputable def c1773trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6a9b9d5e7a55e035b9d5e7a55e6b5b9000fa55e035b9000fa55e535b9000fa55e001b9d5e7a55e6b559000fa55e001b9000fa55e03559000fa55e6b55401f57a4e6aa94000fa55e53559000fa55e6a9b9000fa55e
noncomputable def c1773trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6b72a3eaf3fea6ab2a000fffea0372a3eaf3fea5372a00007fea6b72a00007fea5372a3eaf3fea5528a00007fea6ab2a00007fea5355901ffa55e6b5b9d5e7a55e0355901ffa55e6b55901ffa55e0372a00007fea
noncomputable def c1773trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1466447157503326) c1773trlrl c1773trlrr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1876402525010370) c1773trll c1773trlr
noncomputable def c1773trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x35add5e7f576535add5e7f576001add5e7f5766b5ad000ff5760000dbc0ff5766a9add5e7f5766a9ad000ff576035ad000ff5766b54d000ff5760354d000ff5765354d000ff576001ad000ff576535ad000ff576
noncomputable def c1773trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6b5aa3eaf3a7e6a9aa000ffa7e035aa3eaf3a7e5355400007a7e001aad5e07a7e535aa3eaf3a7e035aa00007a7e535aa00007a7e6b54d01fff5760354d01fff5765354d01fff5766a9aa00007a7e6b5aa00007a7e
noncomputable def c1773trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888608082982262) c1773trrll c1773trrlr
noncomputable def c1773trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1b9d5e7fd2b6a9b9d5e7fd2b6b5b9000ffd2b035b9000ffd2b535b9000ffd2b00005bc0ffd2b6b559000ffd2b001b9000ffd2b03559000ffd2b0000500007d2b6aa94000ffd2b53559000ffd2b6a9b9000ffd2b
noncomputable def c1773trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x535543eaf3d536b5543eaf3d536aa9400007d535355400007d536b55400007d53035543eaf3d536b55901fffd2b001aa00007d530355901fffd2b535b9d5e7fd2b6b5b9d5e7fd2b5355901fffd2b0355400007d53
noncomputable def c1773trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 59072273972523) c1773trrrl c1773trrrr
noncomputable def c1773trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3588256771) c1773trrl c1773trrr
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55834604918) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1888607665116857) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x1fffd5e7fbc0ff000ff01ffad5e7a000fa01f573eaf33eaf0bc0e8d5e070000700000), (unpackWindows 28 4 5 0x6b5b9535b9035b96a9b9001b96b55953559035596aa946b55453554035546b5ad535ad035ad6a9ad001ad6b54d5354d0354d0000d6b5aa535aa035aa6a9aa001aa0000500000), c1773t⟩
theorem c1773tllll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllll.values = true := by
  decide +kernel
theorem c1773tlllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlllr.values = true := by
  decide +kernel
theorem c1773tlll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1875401058528208) c1773tllll c1773tlllr (by decide +kernel) c1773tllll_closed c1773tlllr_closed
theorem c1773tllrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllrl.values = true := by
  decide +kernel
theorem c1773tllrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllrr.values = true := by
  decide +kernel
theorem c1773tllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466395200038756) c1773tllrl c1773tllrr (by decide +kernel) c1773tllrl_closed c1773tllrr_closed
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1465979745838948) c1773tlll c1773tllr (by decide +kernel) c1773tlll_closed c1773tllr_closed
theorem c1773tlrll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrll.values = true := by
  decide +kernel
theorem c1773tlrlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrlr.values = true := by
  decide +kernel
theorem c1773tlrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 58604861619369) c1773tlrll c1773tlrlr (by decide +kernel) c1773tlrll_closed c1773tlrlr_closed
theorem c1773tlrrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrrl.values = true := by
  decide +kernel
theorem c1773tlrrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrrr.values = true := by
  decide +kernel
theorem c1773tlrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1842574513849) c1773tlrrl c1773tlrrr (by decide +kernel) c1773tlrrl_closed c1773tlrrr_closed
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59020315819177) c1773tlrl c1773tlrr (by decide +kernel) c1773tlrl_closed c1773tlrr_closed
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466396325183208) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trlll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlll.values = true := by
  decide +kernel
theorem c1773trllr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trllr.values = true := by
  decide +kernel
theorem c1773trll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888592682384593) c1773trlll c1773trllr (by decide +kernel) c1773trlll_closed c1773trllr_closed
theorem c1773trlrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlrl.values = true := by
  decide +kernel
theorem c1773trlrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlrr.values = true := by
  decide +kernel
theorem c1773trlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1466447157503326) c1773trlrl c1773trlrr (by decide +kernel) c1773trlrl_closed c1773trlrr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1876402525010370) c1773trll c1773trlr (by decide +kernel) c1773trll_closed c1773trlr_closed
theorem c1773trrll_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrll.values = true := by
  decide +kernel
theorem c1773trrlr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrlr.values = true := by
  decide +kernel
theorem c1773trrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888608082982262) c1773trrll c1773trrlr (by decide +kernel) c1773trrll_closed c1773trrlr_closed
theorem c1773trrrl_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrrl.values = true := by
  decide +kernel
theorem c1773trrrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrrr.values = true := by
  decide +kernel
theorem c1773trrr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 59072273972523) c1773trrrl c1773trrrr (by decide +kernel) c1773trrrl_closed c1773trrrr_closed
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3588256771) c1773trrl c1773trrr (by decide +kernel) c1773trrl_closed c1773trrr_closed
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55834604918) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 3) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1888607665116857) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 396717237
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1033c0030c003c43f30000c00c300ccc000f0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c332c3cc8cc32c00c8c032c30cb0332
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e330383c0e30c38c00ec33cb03f2c3fc8300e
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0c3cc330f0c30c30f33803033030cccc3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 396741237
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c0f000c30330cfccc000f0000c033303ccc0c0f0
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3cfc7f3f10ccf403f1003c4f0f1fc3c433f1
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e300cbc0323003bfcfd033f43cfd3f3f70032
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3f030c30c33c30ff0cefc03830ce3c338c0c3
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
