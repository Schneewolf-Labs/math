import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2787M : Machine 4 := unpackMachine4 24073461217
noncomputable def c2787tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d23281d5b80002c740550000281b72c0000a0400000032818ab4d9d5f6356e36757d80000000060000034e91802ab4d9d5f6396e36757d8
noncomputable def c2787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1553abe3a55151db3d55b45476cf55756e00edb65b72c001f8d55ab1db9e352ab4dcb6c7405565a7d2556ac001f8d62ad00edb4d
noncomputable def c2787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3946538076957) c2787tll c2787tlr
noncomputable def c2787trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa2d9d54f8002800050e000ad3a543800280edcaa2a8a0000e0b9628000382b4553abe3a55ab4eaf8f1b72d3abe3c4000372d382
noncomputable def c2787trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb72c76cebcedcb0007697000076e5a5d5ab1db3af3e5b803b676800065a7483d5a2d9d54fb968b67553ed5b803b67680550007697
noncomputable def c2787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381750687038) c2787trl c2787trr
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448828664041) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1db96cea76cdb9680ed69d3969c0038000), (unpackWindows 15 3 5 0x1cb7356e455a2ab56e595ab72d1d5a31544aa8da2a545402a80028000), c2787t⟩
theorem c2787tll_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tll.values = true := by
  decide +kernel
theorem c2787tlr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tlr.values = true := by
  decide +kernel
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3946538076957) c2787tll c2787tlr (by decide +kernel) c2787tll_closed c2787tlr_closed
theorem c2787trl_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787trl.values = true := by
  decide +kernel
theorem c2787trr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787trr.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381750687038) c2787trl c2787trr (by decide +kernel) c2787trl_closed c2787trr_closed
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448828664041) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 24073469217
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d232810155769f094055000028196a40000a0400000032817ab0dbc6b2312d36f1ac80000000060000034e91802ab0dbc6b2352d36f1ac8
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a0000e0a4f55e357e1562578d5fa65a95e357e993d476df1140555e357e196a4001f4d55891db7d3553d476df1154f55e357e1
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479884700981) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a9edbc555800280edbaac4b403b6f2b52d00edbcac4b4000247b52d000091e0000dbb4e08002800050e000ad3a5438aac36ed91e
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x96a476de3ae5a90007697000076dda5d5891db78ebc4b403b65780005da7483c49edbc555b527b6f15567ab003b65780550007697
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106604852566) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3651393291138) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b6edbc5b7680ed69d3769c0038000), (unpackWindows 15 3 5 0x1a96b12d3d582ab12d495896a4fc49ef53caa7c9ea53d402a80028000), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479884700981) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106604852566) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3651393291138) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 24073493217
noncomputable def c2789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c33103fc03f30cfcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd03334cccd00334c30d33c34c0cd300340ff133fc4ccf1303c40cf130fc4cc0d
noncomputable def c2789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2789tll c2789tlr
noncomputable def c2789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303ff3fce03fccccffccf3b3cce0cf3b3f0eccc383f0ecc3383fce
noncomputable def c2789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2789trl c2789trr
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2789t⟩
theorem c2789tll_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tll.values = true := by
  decide +kernel
theorem c2789tlr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tlr.values = true := by
  decide +kernel
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2789tll c2789tlr (by decide +kernel) c2789tll_closed c2789tlr_closed
theorem c2789trl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trl.values = true := by
  decide +kernel
theorem c2789trr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trr.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2789trl c2789trr (by decide +kernel) c2789trl_closed c2789trr_closed
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 24073501217
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303230f34c0cd00f340fcd003c40f310fcc4c031000c00ff00ccc40ff1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff303fc3fce03fcc33ff0cf38fff20c0380ff20cfc8f3f20ffc80fce
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 24073509217
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320ccc8cccd30f34cfcd003c40ff1000c00ff0300c4c0cd
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0ff3303fc0cff0c03833ce00fc833f203fc83fce
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 24073541217
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15589db3bb58ddc001eed63788007bb50155369ea96f1b800089d2aaad9b6275d770007bb50000748ca0637880002810000000ca0405500002810000000060000034e918075e20000a06eeb800089d
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de2001da5c0001db36970154001da5ef1b80ed7460001369d20dd788007697bbae03b5d18002b4e950e000a03b66a8000366d3822a8a0000e0af128000382000a000143ab1b80ed746
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962320447693) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76cdb3680ed69d3369c0038000), (unpackWindows 12 3 5 0xbc6f58deeeb95558de2ebc5558c6ee75dc02a80028000), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962320447693) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 24073549217
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f203fcb303230ff4cffd0cfc80ff1300f4c031000c00ff0003c4c0fd
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfffcff380ff3303fc33ceccf3b300ecffc8300ecc3383fce
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 24073573217
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 24073581217
noncomputable def c2795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f103fc7f0f10cfc4f3f1f00c400f1000c00ff0300c4f0f1
noncomputable def c2795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdf3ff4c3fdf0ff40ffd303f7c0fd3ffc7fff1f00f403fd
noncomputable def c2795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2795tll c2795tlr
noncomputable def c2795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cefcf38f0cefc33833ce03fc8300e0cfc8f3f2fcfcbf00e
noncomputable def c2795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff03fccc0ff0ff38ffcefff3bc0ff
noncomputable def c2795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2795trl c2795trr
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2795t⟩
theorem c2795tll_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tll.values = true := by
  decide +kernel
theorem c2795tlr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tlr.values = true := by
  decide +kernel
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2795tll c2795tlr (by decide +kernel) c2795tll_closed c2795tlr_closed
theorem c2795trl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trl.values = true := by
  decide +kernel
theorem c2795trr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trr.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2795trl c2795trr (by decide +kernel) c2795trl_closed c2795trr_closed
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 24073589217
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032303f4c3fd33ff400f1000c00ff0300c40ff1
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0ff3303fc33ce03fc83ff20c0383fce
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 24137493217
noncomputable def c2797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd30334cf0d003340ccd33034cff130034c3f1033c4ccf103fc4c30d
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2797tll c2797tlr
noncomputable def c2797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c0383ff2cffcb300eccfcb3cf20cfcb3f32cf0cb3332cc3c80ff2
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0ff3303fcc3ff0ff3833ceccf3b30ce0fc3b3f0ecf33b3fce
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2797t⟩
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tll.values = true := by
  decide +kernel
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trl.values = true := by
  decide +kernel
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 24137573217
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 24201445217
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc300e03fccc0ffcc0c833f2000c0c031003c40ff2
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 24265445217
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303fcff20fcb3f2c3c4030c0c40f130c8c0e
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 24393445237
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c3c703103c40cc00c000cc330c32
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 24393445277
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0c00e303b3c3c3c703103c70cc00c00cc00c4c32
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 24393445297
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c70f130cb0cc00c000c0333031
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff3c3030f0c30f0cfc3
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 24393445477
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0c0f1c3c70fc00c00fcc0c4c32
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 24393445497
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3f30c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 24457493217
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffccc3833c3ccf0f300e3333730320c038330e
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 24457573217
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43ff0000c033f003fc0c031
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc3fce0cf0c300e03ff4cffdcc0c833ce
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 24521453217
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0ce0f0cfc3303800d30c80f100c3031c3c40ce
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 24521493217
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233c7cf100340f100c3030c0c70f1
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3f0380cec33b3c3
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 24713445337
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3233cc400f1cc0c8c031000c00c3003c30cc31
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc3c0eccfcb3ff20c03833c3
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 24713445397
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f32003c73032cf0c8cc31000c00f0c300c4cf31
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc0c03cffc8300e0f03833c3
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 24713445497
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc300e0cf0c00f1000c00f3c300c73032
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 24777493217
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32003c40f0dcc0c8cc31000c00c30300c4cf31
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc3c0eccfcb3ff20c03833c3
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 24777573217
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf4cf3d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3303fc33ce0c3383cce0ff38cffdcc0c8c3fd333f403fd03ff4300e
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 24841453217
noncomputable def c2815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d303c403f1c0fc400f1000c30030300c700f1
noncomputable def c2815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0c33833c3ccf0f0f0e0c03b300e03c38cf0e
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2815t⟩
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tl.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tr.values = true := by
  decide +kernel
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 24841493217
noncomputable def c2816tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x555528166f800024750cd8012af001500000a0400000032812dd12aaaac2f744aaaab0000000006000004aaaab001512aaaac00cd8012af0
noncomputable def c2816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba1803bf78511400008c9001803bf784a8600efde1015009562a4b7402558a9016f5556e84b7bd555ba1bdef5556e86f7402558a9
noncomputable def c2816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760568737) c2816tll c2816tlr
noncomputable def c2816trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb741df8646bdd077e19180cd8007e3e4336001f8f80541df86468a220000e08002800040e2a1809555b6e86025556d2a0a0000e080001df8616
noncomputable def c2816trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4450001df1c00280efc232a2203bf08ee8880efc232a22004915ae888012456016f2aa9158b7bcaaa456bdef2aa91580540007797
noncomputable def c2816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749380694) c2816trl c2816trr
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613059437) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x12a801201df2aa80038000), (unpackWindows 16 3 5 0x4336066ef7b96f7016f7444a88dd0c2a180032f7416e8445002a00028000), c2816t⟩
theorem c2816tll_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tll.values = true := by
  decide +kernel
theorem c2816tlr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tlr.values = true := by
  decide +kernel
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760568737) c2816tll c2816tlr (by decide +kernel) c2816tll_closed c2816tlr_closed
theorem c2816trl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trl.values = true := by
  decide +kernel
theorem c2816trr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trr.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749380694) c2816trl c2816trr (by decide +kernel) c2816trl_closed c2816trr_closed
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613059437) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 24841573217
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f400f100fc40ff103fc03ff0000c030f00cfc0c031
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3303fc30ce0cf383fcecc0c8300e30ff40ffd33ff40f0e
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 25033445237
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfccc0e0fccff3c3c703103c4ccc00c300cf330c32
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 25033445277
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f330383f33fccc3203c70f100c40303333cccc0c700e
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 25033445337
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7303230cc4c031330c4cf313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc33f30ffccccff0c03b33f2cffcb30f2ccccb3f32cf3c83c0e
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 25033445377
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcff303fc3f3cc38f0ecfccc0ec3c4c32c0c40303333ccc03c430e
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 25033445477
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfc0e0fccff330c80f1c3c7cfc00c0cfcc0c4c0e
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 25033445497
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0fcc0f1c3c4c323ff3ffc00c0cfcf3f3031
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff3fcfff3f0fccff
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 25161453217
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfcce0fccff3303b00d30c80f100c3031c3c4cce
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 25353445237
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3303fc00f1cc0c8300e00f300fcc000c0000c00330c031
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 25417493217
noncomputable def c2826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2826tll c2826tlr
noncomputable def c2826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf038330ecc03b3ff20c0383c0ecf3cb3f32cc3cb3c3233f373032ccccb33f2
noncomputable def c2826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc3ff3cffccccff0cfcf33cecff3b30ce0fc3b3f0ecf33b33f3
noncomputable def c2826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2826trl c2826trr
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2826t⟩
theorem c2826tll_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tll.values = true := by
  decide +kernel
theorem c2826tlr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tlr.values = true := by
  decide +kernel
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2826tll c2826tlr (by decide +kernel) c2826tll_closed c2826tlr_closed
theorem c2826trl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trl.values = true := by
  decide +kernel
theorem c2826trr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trr.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2826trl c2826trr (by decide +kernel) c2826trl_closed c2826trr_closed
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 25417573217
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43ff0000c033f003fc0c031
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc3fce0cfcc300e03ff4cffdcc0c833ce
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 25481573217
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff1303f43ff0000c033f003fc0c031
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff03f383fce0cfcc300e03ff4cffdcc0c833ce
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
