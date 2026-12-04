import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2507M : Machine 4 := unpackMachine4 6197075217
noncomputable def c2507tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x52aca00009cd89a95d001396e854d4a00009cd89cd4a0272fcd004d4a00009cd89cd4a00009cd80026a00009ca804d4a0272fcd000007000036900000000000180000004e75118000007cea2369054d4a0272fcd0
noncomputable def c2507tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6d99d00000d446d99d000000000320154e7d4e5f96e89ce7d4e5f96e800000cea232010027d4e5f96e852a7d4e5f96e854e7d001396e852a7d001396e804e7d001396e89ce7d001396e804e7d4e5f96e8
noncomputable def c2507tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2735895451368) c2507tlll c2507tllr
noncomputable def c2507tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4d4a0272d9f554d4a0272d9f554e6a4e5f9d2952a6a4e5f9d2904e6a4e5f9d299ce6a4e5f9d290001300139d299a95600139d2954e6a00139d2952a6a00139d2904e6a00139d299ce6a00139d290026a4e5f9d29
noncomputable def c2507tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x52a73cbf2d9f504e73cbf2d9f500013cbf2d9f59a953cbf2d9f500273cbf2d9f504e730272d9f554e730272d9f5002730272d9f5000130272d9f59a9530272d9f552a730272d9f59ce730272d9f5
noncomputable def c2507tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2758992542751221) c2507tlrl c2507tlrr
noncomputable def c2507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2654291074345) c2507tll c2507tlr
noncomputable def c2507trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9a953cbf3aeaa00273cbf3aeaa9ce730273aeaa04e730273aeaa54e730273aeaa00013cbf3aeaa9a9530273aeaa002730273aeaa00000d44643829ce73cbf2d9f50000000064382000130273aeaa52a730273aeaa
noncomputable def c2507trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x26a0000050f0026a4e75150f04d4a000004839a95600000483559560000048304d4a0273aeda54d4a0273aeda9ce73cbf3aeaa04e73cbf3aeaa54e73cbf3aeaa000000273a8ce9cd4a0273aeda
noncomputable def c2507trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1454051714903722) c2507trll c2507trlr
noncomputable def c2507trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x52a734e5f953704e734e5f95379ce730013953704e730013953754e7300139537002734e5f95379a95300139537002730013953700013000035379cd4a00000b2752aca00000b2700013cea2353752a7300139537
noncomputable def c2507trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x9ce6a0272f5679a954001397eb9a9560000956704e6a0272f56754e6a0272f56704e6a0000956754e6a0000956704d4a0273aa479ce734e5f95379cd4a00139b3f52a6a000095679ce6a00009567
noncomputable def c2507trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1493632026645815) c2507trrl c2507trrr
noncomputable def c2507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1492355106474791) c2507trl c2507trr
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1493634133449205) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x273a4e5f9001394e7510272f00009cea230000300000), (unpackWindows 18 4 5 0x9a9569ce7354e7304e7352a73002739a9530001352aca9ce6a54e6a04e6a52a6a0026a9cd4a54d4a04d4a00000), c2507t⟩
theorem c2507tlll_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tlll.values = true := by
  decide +kernel
theorem c2507tllr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tllr.values = true := by
  decide +kernel
theorem c2507tll_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2735895451368) c2507tlll c2507tllr (by decide +kernel) c2507tlll_closed c2507tllr_closed
theorem c2507tlrl_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tlrl.values = true := by
  decide +kernel
theorem c2507tlrr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tlrr.values = true := by
  decide +kernel
theorem c2507tlr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2758992542751221) c2507tlrl c2507tlrr (by decide +kernel) c2507tlrl_closed c2507tlrr_closed
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2654291074345) c2507tll c2507tlr (by decide +kernel) c2507tll_closed c2507tlr_closed
theorem c2507trll_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trll.values = true := by
  decide +kernel
theorem c2507trlr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trlr.values = true := by
  decide +kernel
theorem c2507trl_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1454051714903722) c2507trll c2507trlr (by decide +kernel) c2507trll_closed c2507trlr_closed
theorem c2507trrl_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trrl.values = true := by
  decide +kernel
theorem c2507trrr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trrr.values = true := by
  decide +kernel
theorem c2507trr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1493632026645815) c2507trrl c2507trrr (by decide +kernel) c2507trrl_closed c2507trrr_closed
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1492355106474791) c2507trl c2507trr (by decide +kernel) c2507trl_closed c2507trr_closed
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 3) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1493634133449205) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 6206675217
noncomputable def c2508tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x27d001396e852a7d001396e852aca00009cd854d4a00009cd89cd4a00009cd89a95d001396e80026a00009ca89a9560272fcd00000700003690000000000018000000cea2918000007d452369004d4a00009cd8
noncomputable def c2508tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x52a6a00139d299aa6a00139d29000008a46d99d00000d4523201000000006d99d0026a00139d2954d5d4e5f96e89cd5d4e5f96e89ce7d001396e804e7d001396e854e7d001396e804d5d4e5f96e80000000003201
noncomputable def c2508tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2720728639313640) c2508tlll c2508tllr
noncomputable def c2508tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9a9530272d9f504d530272d9f59cd4a0272d9f504d4a0272d9f554d4a0272d9f5000130272d9f504d4a4e5f9d5954d4a4e5f9d590001300139d2954e6a00139d299ce6a00139d299a95600139d299cd4a4e5f9d59
noncomputable def c2508tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x4e6acbf2d9f554e6acbf2d9f50026acbf2d9f552a6acbf2d9f59aa6acbf2d9f504e730272d9f554e730272d9f552a730272d9f59cd530272d9f5002730272d9f59aa730272d9f59ce730272d9f5
noncomputable def c2508tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1492393802258933) c2508tlrl c2508tlrr
noncomputable def c2508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86217174785321) c2508tll c2508tlr
noncomputable def c2508trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x54e730273aeaa9ce730273aeaa9aa730273aeaa002730273aeaa52a730273aeaa04e730273aeaa04d530273aeaa54d530273aeaa000130273aeaa0000000064382000008a4643829a9530273aeaa9cd530273aeaa
noncomputable def c2508trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5595600000483000004e75148304d4a0000048354d4a0273aeda9cd4a0273aeda9a956000004839ce6acbf3aeaa000000273a8ce04e6acbf3aeaa52a6acbf3aeaa9aa6acbf3aeaa54e6acbf3aeaa04d4a0273aeda
noncomputable def c2508trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2657711533738) c2508trll c2508trlr
noncomputable def c2508trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x4e730013953754e730013953752a73001395379a9530013953700273001395379aa730013953704d4a4e751b2700013000035379cd4a00000b270026acea2950f54d4a00000b2752aca00000b2700013d4523537
noncomputable def c2508trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x9aa6a0272f56752ad4001397eb54e6a000095679ce6a000095679a956000095679a9560273aa4752a6a000095679cd534e5f953704d534e5f953754d534e5f953754d4a00139b3f04e6a00009567
noncomputable def c2508trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760268108240183) c2508trrl c2508trrr
noncomputable def c2508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2654289790223) c2508trl c2508trr
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760232873941493) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x273a4e5f9001394e7510272fcea2900009d45230000300000), (unpackWindows 23 4 5 0x9a9569ce7354e7304e739aa7352a73002739cd5354d5304d539a9530001352aca9ce6a54e6a04e6a9aa6a52a6a0026a9cd4a54d4a04d4a00000), c2508t⟩
theorem c2508tlll_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tlll.values = true := by
  decide +kernel
theorem c2508tllr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tllr.values = true := by
  decide +kernel
theorem c2508tll_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2720728639313640) c2508tlll c2508tllr (by decide +kernel) c2508tlll_closed c2508tllr_closed
theorem c2508tlrl_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tlrl.values = true := by
  decide +kernel
theorem c2508tlrr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tlrr.values = true := by
  decide +kernel
theorem c2508tlr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1492393802258933) c2508tlrl c2508tlrr (by decide +kernel) c2508tlrl_closed c2508tlrr_closed
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86217174785321) c2508tll c2508tlr (by decide +kernel) c2508tll_closed c2508tlr_closed
theorem c2508trll_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trll.values = true := by
  decide +kernel
theorem c2508trlr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trlr.values = true := by
  decide +kernel
theorem c2508trl_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2657711533738) c2508trll c2508trlr (by decide +kernel) c2508trll_closed c2508trlr_closed
theorem c2508trrl_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trrl.values = true := by
  decide +kernel
theorem c2508trrr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trrr.values = true := by
  decide +kernel
theorem c2508trr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760268108240183) c2508trrl c2508trrr (by decide +kernel) c2508trrl_closed c2508trrr_closed
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2654289790223) c2508trl c2508trr (by decide +kernel) c2508trl_closed c2508trr_closed
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 3) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760232873941493) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 6209875217
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff40c100c0cf0f3c30c1
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333ff320ccb3323cc8033
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 6273875257
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdcff4ffdf3f70c133f43fdc004c0cf030cf000c3c30f3c00c1
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc0cfcf200cf00fc3cbf3203cb332f0c83323cc8cf2
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 6273875277
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fd0304c0cf030cf000c0c30f3c30c1
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0ccc0f33c80f2c3c8f320ccb332fccbcf2
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 6273875337
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c033300c3c030000c000c030300c3c0c00c
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf300ccc00f0c03c30f200ff40332303cb0033
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 6273875477
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cfdf3f73fd0304c3cf0f0cf000c3c30f3c30c1
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03c033c0cfc0f33c80f2c3c8f320ccb332fccbcf2
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 7681875277
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c103f4f0c0c3330c030400cc030cf000c0c30f3c0c0c
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0f23cc80f2303f0320cc8ffd0ff73fd00cb332
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 8385875297
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c103f4f0c0c3330c030400cc030cf000c0c30f3c0c0c
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0f3c0cc0f3303f3323cc8ffd0ff73fd0cc8033
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 8833875297
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c10c30ccc03f400c3033c3000c0c3033c3c0c
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03cccf03cf00f303c3f200cccf20cc80f2f3cb033
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 8513875397
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f430c3c300c133c3cf000c3c30fcc0c0c
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0ffc3cccf3cc80333ff4c320cc800f
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 8577875397
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0c10ff43323033c0c00c0cf0003030c
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303fc0ffc3fcf3f0ccf33fccc00f
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 7691475457
noncomputable def c2519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc0f0c3c0cf3cf000c0c3033c003c
noncomputable def c2519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7cc103f70c13007c010304cc1
noncomputable def c2519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2519tll c2519tlr
noncomputable def c2519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2ccc8f3203cb032cff4ffd00c8332
noncomputable def c2519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f30ec038c0e0c38f0e
noncomputable def c2519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2519trl c2519trr
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2519t⟩
theorem c2519tll_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tll.values = true := by
  decide +kernel
theorem c2519tlr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tlr.values = true := by
  decide +kernel
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2519tll c2519tlr (by decide +kernel) c2519tll_closed c2519tlr_closed
theorem c2519trl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519trl.values = true := by
  decide +kernel
theorem c2519trr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519trr.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2519trl c2519trr (by decide +kernel) c2519trl_closed c2519trr_closed
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 7723475457
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010304cc130f3c3c00c3c3033c033c
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f833ef03ccf20ff7c320cc8c3e
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 7681875477
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cbc0ff0cbcfd0ff43320307c3c0cf0cf000c3c3030f0cfd
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 7937875497
noncomputable def c2522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f0cf000c0c30f0c3cf0
noncomputable def c2522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c1ccf0f3cfcf30c1
noncomputable def c2522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2522tll c2522tlr
noncomputable def c2522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ccbf32000c332cff4ffdfff7332
noncomputable def c2522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f00ff00ccc3f30cc0f
noncomputable def c2522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2522trl c2522trr
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2522t⟩
theorem c2522tll_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tll.values = true := by
  decide +kernel
theorem c2522tlr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tlr.values = true := by
  decide +kernel
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2522tll c2522tlr (by decide +kernel) c2522tll_closed c2522tlr_closed
theorem c2522trl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522trl.values = true := by
  decide +kernel
theorem c2522trr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522trr.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2522trl c2522trr (by decide +kernel) c2522trl_closed c2522trr_closed
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 7809875597
noncomputable def c2523tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cccc0f3300c3c00330000c0f0303f0c03330
noncomputable def c2523tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03c3ccf0f00c3c3f3c0303ccc0f0cc3c
noncomputable def c2523tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2523tlll c2523tllr
noncomputable def c2523tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d303040cc133304c301cccf0c0013300400c1
noncomputable def c2523tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f730fd033f4c33d030f4cc3d00cf430fd
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2523tlrl c2523tlrr
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2523tll c2523tlr
noncomputable def c2523trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332cc0c83c32cf0cb33fdcf3f403fd0cff43032
noncomputable def c2523trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3303ccc0c3c03cccc83003cc00f3c03
noncomputable def c2523trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2523trll c2523trlr
noncomputable def c2523trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3cfc0f0cc3f3cc3cc30c0cc30f30cf00f
noncomputable def c2523trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33ccccf0f33cf0cf0033cc0cf0c33c0ccf
noncomputable def c2523trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c2523trrl c2523trrr
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2523t⟩
theorem c2523tlll_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlll.values = true := by
  decide +kernel
theorem c2523tllr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tllr.values = true := by
  decide +kernel
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2523tlll c2523tllr (by decide +kernel) c2523tlll_closed c2523tllr_closed
theorem c2523tlrl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlrl.values = true := by
  decide +kernel
theorem c2523tlrr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlrr.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2523tlrl c2523tlrr (by decide +kernel) c2523tlrl_closed c2523tlrr_closed
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trll_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trll.values = true := by
  decide +kernel
theorem c2523trlr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trlr.values = true := by
  decide +kernel
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2523trll c2523trlr (by decide +kernel) c2523trll_closed c2523trlr_closed
theorem c2523trrl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trrl.values = true := by
  decide +kernel
theorem c2523trrr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trrr.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c2523trrl c2523trrr (by decide +kernel) c2523trrl_closed c2523trrr_closed
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 9025875237
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d0ff433dccf4f3dc0300c100c0cf0f3c30c1
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccfccc8f323ff7ffd0ccbf32
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 9025875297
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d0ff433dccf4f3dc0300c100c0cf0f3c30c1
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c003330fcc3ccc8f323ff7ffd0ccbf32
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 9025875537
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332330c0c100c0cf0c0f033d
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 9025875597
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4332330c0c100c0cf0c0f033d
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 9157075217
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d3cf7f3d03070c100c0cf0f3c033d
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccf3ccbf32fff4332cccb00e
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 9160275217
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4f3d0cf733dfcf403d03070c1f3c003030c0cf0000703d
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf330f00e300fcc33cc8332ccc80323ff7ffdc0cbf32
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 9163475217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3cf433dccf7f3d00f40c1c304cf000c0c30f3c303d
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf330f00e300fcc33cc8332ccc80323ff7ffdc0cbf32
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 9166675217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff7f3dccf4f3d03f703dc30403df3c003030c0cf0030433d
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf330c003300fcc3fccb3323ccb032fff40320ccb00e
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 9173075217
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f4cf000c0c30f0c3cf0
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4f3df0f433dccf7f3d
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7032
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcc3300fc03330cc0f
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 9176275217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c0133c3cf000c0c30f0c0001
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7f3d03f70fd0cf733dc0f4c3df0f4f3d
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb33200cb032cff4ffdfff4c32
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3303fc0f300fc03c038c0ef038cc3
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 9179475217
noncomputable def c2534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f4cf000c0c30f0c3cf0
noncomputable def c2534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4f3df0f433dccf7f3d
noncomputable def c2534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2534tll c2534tlr
noncomputable def c2534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb032cff4ffdfff4c32
noncomputable def c2534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333ccc3c038c03f00fcc3
noncomputable def c2534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2534trl c2534trr
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2534t⟩
theorem c2534tll_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tll.values = true := by
  decide +kernel
theorem c2534tlr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tlr.values = true := by
  decide +kernel
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2534tll c2534tlr (by decide +kernel) c2534tll_closed c2534tlr_closed
theorem c2534trl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trl.values = true := by
  decide +kernel
theorem c2534trr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534trr.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2534trl c2534trr (by decide +kernel) c2534trl_closed c2534trr_closed
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 9182675217
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3cf433dccf7f3d00f40c1c304cf000c0c30f3c303d
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf330cc03f00fcc3fccb3323ccb0323ff7ffd0ccb00e
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 9189075217
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3cf433dccf7f3d00f40c1c304cf000c0c30f3c303d
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0ffccb3323ccb0323ff7ffd0ccb03e
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 9192275217
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf4f3dfcf40c1c307cf000c0cf0300433d
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f03e330fcc33ccbf32fff4332ccc803e
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 9195475217
noncomputable def c2538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f4cf000c0c30f0c3cf0
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4f3df0f433dccf7f3d
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2538tll c2538tlr
noncomputable def c2538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccb032cff4ffdfff4c32
noncomputable def c2538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcc3300fc03330cc0f
noncomputable def c2538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2538trl c2538trr
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2538t⟩
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tll.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tlr.values = true := by
  decide +kernel
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538trl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trl.values = true := by
  decide +kernel
theorem c2538trr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trr.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2538trl c2538trr (by decide +kernel) c2538trl_closed c2538trr_closed
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 9198675217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd3cf433dccf7f3d00f40c1c304cf000c0c30f3c303d
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0ffccb3323ccb0323ff7ffd0ccb03e
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 9205075217
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb03e330c33d00c0cf003043fd
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 9208275217
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccfc0f833eccf833d0ff40c100c0cf03304332
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 9214675217
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccb03e330c33d00c0cf003043fd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 9227475217
noncomputable def c2543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c307cf000c0c3033c0c01
noncomputable def c2543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff7f3d0cf733d3cf40fd
noncomputable def c2543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2543tll c2543tlr
noncomputable def c2543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efcc800ec03b33200cb0320cc8f32
noncomputable def c2543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333ccc3000f003300fcc3
noncomputable def c2543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2543trl c2543trr
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2543t⟩
theorem c2543tll_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tll.values = true := by
  decide +kernel
theorem c2543tlr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tlr.values = true := by
  decide +kernel
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2543tll c2543tlr (by decide +kernel) c2543tll_closed c2543tlr_closed
theorem c2543trl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trl.values = true := by
  decide +kernel
theorem c2543trr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trr.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2543trl c2543trr (by decide +kernel) c2543trl_closed c2543trr_closed
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 9237075217
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333c3320038cc3030433d00c0cf030043fd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 9259475217
noncomputable def c2545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c1c307cf000c3c3033c0c01
noncomputable def c2545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff7f3d0cf733d3cf4cfd
noncomputable def c2545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2545tll c2545tlr
noncomputable def c2545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efcc803ec0fb33230cbc320cc8f32
noncomputable def c2545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333ccc3000f003f00fcc3
noncomputable def c2545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2545trl c2545trr
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tll_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tll.values = true := by
  decide +kernel
theorem c2545tlr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tlr.values = true := by
  decide +kernel
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2545tll c2545tlr (by decide +kernel) c2545tll_closed c2545tlr_closed
theorem c2545trl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trl.values = true := by
  decide +kernel
theorem c2545trr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545trr.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2545trl c2545trr (by decide +kernel) c2545trl_closed c2545trr_closed
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 9269075217
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c10f0433d3fc0c0100c00f033c0f01
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f00f8cc33f0f30f
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 9345875277
noncomputable def c2547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3300c3033cf000c0c3033c000c
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf403d3c300c1c30703d
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2547tll c2547tlr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8ffdc3f43fdcff4032
noncomputable def c2547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333ccc303cb0f2300fcc3
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2547t⟩
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tll.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tlr.values = true := by
  decide +kernel
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trl.values = true := by
  decide +kernel
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547trr.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 9345875477
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40c130f7c3d30f3c3c00c3c3033c033c
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff00ccc3f03c332f3f43fdf0c8cf2
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 9665875277
noncomputable def c2549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0300c1c304cf000c0c30f0c3cf0
noncomputable def c2549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7f3d03f733d30f7c3d0cf4f3d
noncomputable def c2549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2549tll c2549tlr
noncomputable def c2549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c2549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf330cfc3333ccc0f
noncomputable def c2549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2549trl c2549trr
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2549t⟩
theorem c2549tll_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tll.values = true := by
  decide +kernel
theorem c2549tlr_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tlr.values = true := by
  decide +kernel
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2549tll c2549tlr (by decide +kernel) c2549tll_closed c2549tlr_closed
theorem c2549trl_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549trl.values = true := by
  decide +kernel
theorem c2549trr_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549trr.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2549trl c2549trr (by decide +kernel) c2549trl_closed c2549trr_closed
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 9665875297
noncomputable def c2550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0300c1c304cf000c0c30f0c3cf0
noncomputable def c2550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7f3d03f733d30f7c3d0cf4f3d
noncomputable def c2550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2550tll c2550tlr
noncomputable def c2550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8ffdf3f43fdcff7ffd
noncomputable def c2550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf330cfc3333ccc0f
noncomputable def c2550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2550trl c2550trr
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2550t⟩
theorem c2550tll_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tll.values = true := by
  decide +kernel
theorem c2550tlr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tlr.values = true := by
  decide +kernel
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2550tll c2550tlr (by decide +kernel) c2550tll_closed c2550tlr_closed
theorem c2550trl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550trl.values = true := by
  decide +kernel
theorem c2550trr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550trr.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2550trl c2550trr (by decide +kernel) c2550trl_closed c2550trr_closed
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 9665875337
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c33d0ff43323033c0c00c0cf000300c1
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 9665875397
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00f4c3df0f7c0c00c3c3033c00c1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33ccc0ff03cc33f3f43fd0ccbc33
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 9665875477
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7c3c00c3c3033c00c1
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03c332f3f43fdf0cbc33
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 9665875537
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff0ff000c0cf00fc3c3c
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333c3fd03043c10cf4332
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 9665875597
noncomputable def c2555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff433233cc0c100c0cf0f0f033d
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  decide +kernel
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 9739475217
noncomputable def c2556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c307cf000c0c3033c3c01
noncomputable def c2556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f4f3df0f433dccf7f3d
noncomputable def c2556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2556tll c2556tlr
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333ccf330cfc33f3ccc0e3ccbf320cc8ffdfff7032cccbc0e
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556tll_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tll.values = true := by
  decide +kernel
theorem c2556tlr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tlr.values = true := by
  decide +kernel
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2556tll c2556tlr (by decide +kernel) c2556tll_closed c2556tlr_closed
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 9771475217
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf7c0100c3c3033c00c1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cccf3f03cc3e0ff7c320ccbc3e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 9800275217
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf700100c3c3033c00c1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cccf3f03c3320ff4c32f0cbc0e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 9803475217
noncomputable def c2559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f4cf000c0c30f0c3cf0
noncomputable def c2559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4f3df0f433dccf7f3d
noncomputable def c2559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2559tll c2559tlr
noncomputable def c2559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccb032cff4ffdfff7c32
noncomputable def c2559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf330cfc3333ccc0f
noncomputable def c2559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2559trl c2559trr
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559tll_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tll.values = true := by
  decide +kernel
theorem c2559tlr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tlr.values = true := by
  decide +kernel
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2559tll c2559tlr (by decide +kernel) c2559tll_closed c2559tlr_closed
theorem c2559trl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559trl.values = true := by
  decide +kernel
theorem c2559trr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559trr.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2559trl c2559trr (by decide +kernel) c2559trl_closed c2559trr_closed
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 9806675217
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff7f3dccf4f3d33f7c3dc304c3df3c0030f0c0cf0030433d
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf33cf033f0cfcf3fccb3323ccbc32fff4c320ccbc0e
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 9816275217
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c3033c0c3d
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03fc0e0ff7c320ccbc33
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 9819475217
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f433d03f40c100f7c3000c0c3033c0c3d
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03cccff0cccf3303cc0ef03833200cbc320038c33
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 9822675217
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d0cf4cfd030403d00c3c3033c0c3d
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33ccc0ff03cc33f0c8332f03bc33
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 9829075217
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c3033c0c3d
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03fc3e0ff7c320ccbc33
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 9832275217
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c33230fbc3e030433d00c0cf0f0043fd
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 9835475217
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c3033c0c3d
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03fc3e0ff7c320ccbc33
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 9838675217
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c3033c0c3d
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03fc3e0ff7c320ccbc33
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 9848275217
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c3033c0c3d
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3f03fc3e0ff7c320ccbc33
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 9854675217
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccbc3e33cc33d00c0cf003043fd
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10123475217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff433d03f40c100c0c3033c003d
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf3303c3ce0cc800e0338c33
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 10155475217
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d33f7cfd0304c3d00c3c3033c3c3d
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cccf3f03fcfe0ccbc3e33f83fe
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 10251475257
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcb3fd3ff4cfd03f70fd0ff40c1303300133c003030c3c30f3c30c1
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cf0e0c3b30e303f00ec3c800e3cc8c320ccb33203c8c0e
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 10251475457
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff40320ff40fdc3f73fd0304c3cf004cf000c0c30f3c30c1
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3830ecc38c0fc03b0f20038f320ccb33203c8c0e
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 10446675217
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf000c00e0c380c300c80fd0ff4cf000c0c300304332
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 11086675217
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83320ff73fd3ff40c1c304cf000c3c30f3c0cfd
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f3c3cfc0fcc38f0e3cc8c0e0c3b033
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 10462675217
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303cf0f0c3833200380030ff40c103f4f3000c0c3033c0032
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 11102675217
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc8c320ff40fd33f4ffdf3c3f3033c3c3000c0c303cc00c1
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f303fc0ffc3cf0e00ccc0e3cc800e0c3800f
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 10283475257
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0304cfdf3f7c0c00c3c3033c3001
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33ef03cc3ef0c833233cbc3e
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 10283475457
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7c3c00c3c3033c3c01
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33ef03cc3ef0c833233cbc3e
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 10478675217
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0f3cf833eccf803e3ccbf32c0fbf3e
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 11118675217
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3f03c33e30fbc3ef0cfc32f3f43fd0304030f0c0cf033f4332
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 11713875217
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0c3cf0f003c332000cc0f0ff40c103f4f3000c0c3033c0032
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 12299475217
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3c040c103f4cf000c0c303cc0c01
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f0cc800e00ccc0f
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 12331475217
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4c320304cfd0ff7cf03007f3000c3c3033c0f01
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c30f3c3ff0f003cc0f3cc803e00cfc0f
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 12353875217
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd33c3cf000c3c30fcc00c1
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0f3cc8033003c30f
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 12673875257
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40c1c007301c307cf03033f3000c3c3033c0f0c
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0ff03c30ffc3c033003cf3230c833203c8c0f
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 12673875437
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4f3c0304cfd33c3cf000c3c30fcc0c3c
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303fc0f03c8033003c30f
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 12673875477
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f7f3c0307cfdf0f3cf030f3f3000c3c3033c0f3c
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3fc0f0c3ff0f003fcf200cff32f0c833203c8c0f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 14110675237
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f03c3c0f330000c3c0300ccc3f330
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f43cfd3f3f7f0c1fc03000c13c3040cfd
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcf30efcc3803320cff4f3fdfcff4330e
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fcf33f3f0fffc3f0ccfff33f
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15423) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15423) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 14081875257
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0c83fd30c833233f70010304cf000c3c30f033cfd
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 14081875277
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7cf0f033c3000c0c3033c00c1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffcc8c3ff0fc332cccbffdcff4ffdc0c8f32
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 14145875297
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff7c0c00c0cf0f3c00c1
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff00333fcf32fff4332cccbf32
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
