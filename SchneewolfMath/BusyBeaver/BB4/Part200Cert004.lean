import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c370M : Machine 4 := unpackMachine4 15491135237
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f100ff7f0cc003c4c0f1f003030cc000c3003030030f0cc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc0fc303ffc3fff0cfc8f3f23cff7f3fd00fcbf3f2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 18051135237
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c8c0f100ff4f0f20c333c031000c300303003000f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33ff3cffff3fffc0fcf0ff0cfcbf00303f0ff0ff
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 20611135237
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xcaa00371324b400dc4c20f65130500015651203cc5596912a70000a0cb5c0002831c280003000000000c00c280003003cc000283083c00cc14
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x19445010080c53c7627e7c76bc7f6867a31000000c501a32867c6436a138729c31a4d5c9928c834ea846b2867c64167e7c76bc
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 115028060756) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x111470220f0d354c8f5b1bdfd57e2c6f7f54000314702ca40d3b614c6a7c6fc93cc0034ca6a7000d329b5c0034ca76a27c6fc9
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x167efd62db89fbf58b6dac93864aba324e192af2913867b7000147200c83efd5633caa0d385ca4b434e1727f6c6fd68802135593f
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 65281979754) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 554782493) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x9f1c6f8674e15594d50d36514450c5003000), (unpackWindows 18 2 6 0x7f6a326b292dcaada8ca47e289f59fb5ca9c31a3d620f3cc008000), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 115028060756) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 65281979754) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 554782493) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 21891135237
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7a7003693083c00cc1420f5576112c9000da4c3cc0002832468000a0c0000000c00c2800030068a0000c02768000a0c
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x91a0034ca4021744f1d0005574484f3000d329bb17618ab000000c5013d84d5b1722b034e474c624ddb210020314f1d
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 106035471444) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7a70d375a800174470220f0d354cac9034dd6a3ee86bc6971ba1af1a5b1e0d39dd58b1d86b798ac761ade4000314702
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2c7937619fbb1ae9ba2d8b1375e938ac4dd7a4c02135573fc6286ba6c800051c803000447200c83eba6e63
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66070440370) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169248609065) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0x86b7614dd5574d50d35d10c5003000), (unpackWindows 16 2 6 0xbb1c6e3ee8ac62c7a7b24c62b1e9da91a3d820f3cc008000), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 106035471444) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66070440370) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169248609065) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 23171135237
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc00f3300cc3033030ccc0030c00c000c300300003000cc
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f1303c43fcccff3000f103f330fcc30f3033ccccf30cfcc
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f203fcb03f230fc833f2c3ff4cffdc0ff4c3fd03ff403f2
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fff33ffc3fc3cff0c0fff03f0f0fc333fc83ff2cffc8cfc3
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 24451135237
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33300cc3033030ccc0030c00c000c300300003000cc
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cfcc0ff333fccccf300fccc0f30c3cc0cf330fcc
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc8cffd00fcb03f230ff40ffd303c403fdc0ff70ffd
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfffcff0c0fffc3ffccfc3ccfc80fc3c3f0c3fc3
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 7811135257
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc333ff0cc0303f0c0fcc33f30000c3303003cc333f0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c73fcc300c400f10cf3333cccc3303ccccf3303fcc
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff403fd30ff40ffd303f40cfd33fc4c03d33cf4ccfd
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3f3ff2cc3c803f20ffc80fc3
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 10371135257
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf73f1ccc40f1c3c403d
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233c83f2cfcb3320ff73fd0cc8f32
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c3c30ccc30f0cfc3
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 20611135257
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c400f10ff3033ccccf333fcc0c3333ff0cc0300ff0000c330300ffc330cc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff30ffc0ff2cc3c803f203f0c0ffd33ff403fd300f4c0fd30ff430f2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 23171135257
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c703d3330fcc00c0c303033031
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3c33f0c3ffcfc8ff2cff4cf20fc83c3
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 137535277
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c4c03d303f430cc000c33030cc0330031
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c33c3ccf0c30c3303c803f23003b30c3
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 143935277
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c730cc000c7300c000c330300c03030cc
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cb03fd30ff4c0fd300f400fdc03f403fd
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c381tll c381tlr
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0c0fc3c0f0cc3c3c3f0f30c3c000c30c330fcb00f200fcb03f23003803c3
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 150335277
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f430cc003c4300c000c03030cc0c3300c
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c30c3cc30c03f2303f403fd300c8c00e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 153535277
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330c0c3333c0ccc0303c0c0cc3330f0cf3c33c30000c33030cccc0300c
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3d30cf400f10ccc73331300f43c31cf0c430310f3333ccccc0c40331
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2300380cf230cc8c0f2333c8c3fd300c8ccfd303f40cfd00ff4cc32
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c303f0c03c30f30f3cc30cf0cccce0c30cc0ce30c3800ce0333b30c3
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 182335277
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03f2300f800f1000c030f00c33003fd
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 185535277
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433f103fc43ff10ff3000f1000c030cc0cf3030f1
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc330ff80ffe33ff8c0fe00fc80ff2300f803fe
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1411135297
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf20ff73fd03f40f1c3c70fd3f30ccc0f30c0c00c000c0330031
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cfcf0f0030f0cff20fcb3f2000cfc3
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 3971135297
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303fd303f403fd003f700f1c00f700fdc00c430cccc330300c000c03030cc03000f1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f0ff0f3fc3c3f0f33c303f0ccfc33030cc3f23000c03f2c00c8c0f2c0fc833c3
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 7811135297
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0c3330031003c4300c000c03030cc0c3300c
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003f33c303f0cc00300ff4c0f200fc833c3
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 10371135297
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0f433dc3c43f100f733d
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030f3f23fcb00303cb0f20ccb3323cc83f2
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3f0f00f330c3c3cf0f30f
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 20611135297
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc03f203f0c00f1000c030f00c33003fd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23171135297
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff40f203f70fd0ff403103c4ccc00c0c0c3f330f1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3f0f03fc3ff0030f0f3f233c83f23fcb3c3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 150335457
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f7c3df3c4ff1ffc7f3d
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bccefff43f233383ce
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 153535457
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c40f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0f0c3f23ff7ffd3338cfdf3f7f3d0cf4f3d03f43fd
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 156735457
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f7f3103c7cf13ff3ffcfcf0cfcf3f3c31
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20038ffdfff403233f7cfd0cf7f3d03f43fd
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfceff380c3fc38ccef03830e3c3bcce
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 182335457
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f233fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 185535457
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c31f0f0cfc00c3c3030f3cfc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f233fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 188735457
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c31f0f0cfc00c3c3030f3cfc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffefff43f233f7cfd0ff4cfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 134335477
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff403fdc0ff730f1c03c430f13c3c730fc303f030fc003f00030300c3c030c03f000f1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c33ceccf3b0fc3c0f38f00e00f38300ec0fc8c3f2cc038c3ce
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 182335477
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xfc300fc8f03e003c400300c3f003fd
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 188735477
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff200ff40ffd00fc83ffc000c030fc0cff000f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 7811135497
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd0c3f3c031003c40f3c000c0303ccc0f0cf3c
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf03f0cf00f0cf3c33c33c3c803f23c00f33c3
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 9091135497
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f0f0fcfcfc0f03cfc0f3f0f00cfc3f030000c0f0303c3c0f3f0
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf40f3dfc0f4333d3ccf400f10c0f7f3fc0cff0f3fcf00c4f03d
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff4fffd3cff7f3fd03ff7f0fd00ff430fd3fcf7ff3d3c3f433fd
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c33ff0cf0cf3c0fc33c03c03f23c3cbf0f2fc00ff00f
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 20611135497
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fdfff303103c7cfc0ff0c3c00c03f033f0ffc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00c3c333cbcf20fcbc3f
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 21891135497
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1c0c40f103f7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0ffcff0ffc3f2f00ccf23ff7ffdf3c83c3
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 134343257
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f400f1cc0f4f03dc00c4f031000c0c00cf0033f031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c303f0cf0ce0cf0f33c300fc830ce00ff4c0f2f03cb30ce
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 134343277
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fd00ff703fd0c3f7003d3c0f730fdc03c7f031003c7c00c000c0000c0c0c4003d
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f0cffc303f0f00c3f030f0fc33c33800cec033b03f2c00c803f2f0fc800c3
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 134343297
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfc0c400f1c03c40031000c0c00cf0030f031
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2c0ff4c3fdf0ff730fd003f700fd0c3f403fd
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc338f0cec000fc3f200fcb03f230fc830ce
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc3f3f0c3fc3cff0f0fc330f0fc3c303f0ccfc3
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 134343337
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f700c00c0c30f0c3c31
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccef33bffdf3f43fd3ff43f2
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 134343357
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d00c4c3100c000cc033c31
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0ce333bccefff40f2f3f43fd3ff43f2
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 134343537
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f703c00c0cf0f3c3c31
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccef33bffdf3f43fd3ff43f2
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 134343557
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4c3d0fc4cf1f3c4ff1f0c43fccff00fc00c303cc3f00f1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0c3ce333bcce3f38ffdfff7cfd03f4cfd0ff43f2
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 7823943217
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0c30f0c00f1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce0f0c3f20ff4ffdfff4cce
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14223943217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdcc0f4f03d303f7f031000c330303c0c400f1
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc0fc3300ff30ce00ff403f20c338f0ce
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 20623943217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0cf0f3c00f1
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce0f0c3f20ff4ffdfff4cce
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 150343237
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc43f13fc40f1f0c7f31f3c4f0ccfc030cc3c00300cc00f00fc3f0c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff3bcce0fc8cce0f38ffdf3f43fd03f7c3d3cf7f3d33f7ffd
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 150343277
noncomputable def c416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f031fc0c400f130c30330c000c0030cc0c33330c
noncomputable def c416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fd0c3f730fd00ff700fdcc0f4f03d003f4c0fd
noncomputable def c416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c416tll c416tlr
noncomputable def c416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ce30fc830cecc33803f2003cb00f2303cb03f2
noncomputable def c416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0f33c3c0f0cc3c30cf0c0fc3
noncomputable def c416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c416trl c416trr
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c416t⟩
theorem c416tll_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tll.values = true := by
  decide +kernel
theorem c416tlr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tlr.values = true := by
  decide +kernel
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c416tll c416tlr (by decide +kernel) c416tll_closed c416tlr_closed
theorem c416trl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trl.values = true := by
  decide +kernel
theorem c416trr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416trr.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c416trl c416trr (by decide +kernel) c416trl_closed c416trr_closed
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 150343297
noncomputable def c417tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e72b165e1ea451cc80156b661e7320055ad9851cac59787a90020f871e14340000000000c000000b61611200083c015250d083d40055ad70
noncomputable def c417tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1cacd000005013cd2c00001405470d00000501ca63400001406b79c0055b2acae2dc59787a9378b7165e1ea43d4700156cab3779c0055b2ac
noncomputable def c417tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 273465237970596) c417tlll c417tllr
noncomputable def c417tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x861114f1d0083c00033454020f85844d150002000c53c75cca600000d15000021611140483cd00000b0d3d47000003455e72b00000d15
noncomputable def c417tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xde2dc55ada614f8b7156b6985ae2dc55ada614f35b5ad871610083c55ad8546ba7500016559de9d400059565472b156b6985
noncomputable def c417tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144919546436421) c417tlrl c417tlrr
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c417tll c417tlr
noncomputable def c417trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2b79c156b61c98b7896b61def4f51c5ad86bc53d47055ad872483e25ad877bddde700005ae55cae90055b5b58b7a40156d6d5cae25ad877bd
noncomputable def c417trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83cdb61c786e51cac000558d9e72b00015636000216b6160f8f51c000156360000000c51c0800006111470220f34000548b9cca600015636
noncomputable def c417trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 975937188094409) c417trll c417trlr
noncomputable def c417trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x147320001665b000011147200c83d400015c4b0083ed86f894e2de9005978d672b796b61bdca2dde5ad86f7272ba40165e35800000c51c803
noncomputable def c417trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x20f52d871738dcade00595ce38b7780165738eb8b7b61be27b51caed86f89ede72bb61be27b3e2ded86f89ef78b7b61be27b
noncomputable def c417trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 535676911183451) c417trrl c417trrr
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144948080439154) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 764830596295573) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0xb61c455ad005956b61b616001568584584450031400050000c0000), (unpackWindows 23 3 6 0x378b7ae2dcf8b779cc9473279cad472b8b7a5cae97329a2de272b8883e28b779cadedde72b79c3d47083d40083c83cd000200000), c417t⟩
theorem c417tlll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlll.values = true := by
  decide +kernel
theorem c417tllr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tllr.values = true := by
  decide +kernel
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 273465237970596) c417tlll c417tllr (by decide +kernel) c417tlll_closed c417tllr_closed
theorem c417tlrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrl.values = true := by
  decide +kernel
theorem c417tlrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrr.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144919546436421) c417tlrl c417tlrr (by decide +kernel) c417tlrl_closed c417tlrr_closed
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trll.values = true := by
  decide +kernel
theorem c417trlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trlr.values = true := by
  decide +kernel
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 975937188094409) c417trll c417trlr (by decide +kernel) c417trll_closed c417trlr_closed
theorem c417trrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrl.values = true := by
  decide +kernel
theorem c417trrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrr.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 535676911183451) c417trrl c417trrr (by decide +kernel) c417trrl_closed c417trrr_closed
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144948080439154) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 764830596295573) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 150343337
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df3c7f3103c7ff1fc3030c3c30c0c00c000cf033c31
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0fcce0fc8cce3f383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 150343357
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f7cf1fcc40f1ffc7c3100c4c313c300300cc030cfc30f31
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3bfce33383f2033bccefff43fd3ff4cfdfcf40fdf3f40f2
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 150343377
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c313033c0c00c0330003030c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3df3c4ff1fcc40f133c7ff1
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00c83f2f3f43fdfcf40fd33f4ffd
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccef0380ce33383ce
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 150343437
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3cfcf3c313fc3ff000c0cf0f3c033c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f2333bcce0ff4ffd03f4cfdf3f7ffd
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 150343457
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d3fc4cf1f3c7ff1fcc7f3cf0c433c00c03303cf00f1
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f38ccef338fcefff43fd3ff4cfdfcf40fdf3f43f2
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 150343497
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3c0fcf00f3c0ccf3333c33cf0033c30cf33330000c033303ccc3c33c
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf7333df00f7303d3c0f4f0f1fc3c7f031cc0c4f031003c4c03d
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212796) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033bc0cecf3f403fd00fc8ccfdf33f430fd303f7c0fd033f43cfd
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0c0fc33c30c33c3ccf0cf3ce0c30c33cecc338f0ceccf3b30c3
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30fc300), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212796) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 150343537
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00c00f00fc0f3c
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1f3c7c310ff0ffcfff3f31
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c424tll c424tlr
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff38ccefff43f2f3383fd33f7cfdfcf4c3df0f4f3d03f4ffd
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 150343557
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4f3df3c7ff130f7c31fcc4f3c00c033cfcf00f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383c3333bcce3f38ffdfff7cfd03f4cfd0ff43f2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 150343577
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f7cf1ffc7c3dfcc7f3cf0c433c00c03303cf00f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0fcce0338cce3f3bffd03c83fd33f7cfd3ff43f2
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 153543217
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3df0f7ff130f433df3c40f133c433100c3c31fcc4ff1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0c3ce333bcce3f3bffd03c83fd33f7cfd3ff43f2
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 156743217
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c4f3100c0c31f0c7f31
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f433d00f4c3df0f4f3d
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383323ff7ffd00c83f2
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccefc380ce33383ce
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 1439943217
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f4ff1ffc7c3d03c73f0f0c70f000c00f00fc03f1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0f0ffce0c0c30f0f38ccef33bffd0ff4ffd0fc8fce
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14239943217
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f130f7c3d3fc3ff000c0cf0f3c3c31
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3c30cfcf3f0fc8cce0ff4ffdfff7cce
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 166343297
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd0c3f400f1cc0f4f03dc00c4f031000c0f00cfc033f031
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc0033cf0ff3c3cc3f8f0fef03c803f20c3fbf0fe
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 166343337
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f7c0c00c000c3033c31
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbffdf3f43fd3ff43f2
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 166343537
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0f0fffd0fc8cfef3f43fdf0f40fd33f4ffd
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14255943217
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f40f100c3c30f0c4c3d
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe0f0c3f20ff4ffdfff4cfe
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 182343237
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f400f1c03c4f03d0cf3333cc000c3000c30333f031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc3c0fc8c3f2c0ff4c3fd00fc8f0fe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 182343257
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f400fdc03f7303dc03c4303d3c0f7f031ccf30f03130f30003000f3303cc0cf3000f1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0f30fe3c3fb0fc330fc803f2c0fcb03fdcc3f403fd30ff430fe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 182343277
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f43f1f0c40f130f43cc3f30ff000c03f0ffc3fcc
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83c333fbcfe0ff83f203f8ffdf3f43fdfff70fe
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 182343337
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c313f33fccfcc7f0c0c30f0c30300300cc000cf0303cc
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33ffbffe33fbffd0fcbcfe0ff4cfdf3f7f3df0f4f3d03f4ffd
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 182343357
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f43f133c7cf13fc7f31f0c43313f300300fc03ccff300f1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefffbcfe0fc8cfe0ffbffd0ff4ffd33f4f3dfcf40fdf3f40f2
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 182343377
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c43cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ff100f4c3df3c43f1fcc40f133c4ff1
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ffdfff433233f7cfd3cf7f3d03f43fd
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 182343437
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4ffcfff3c3133f3cfc00c3c30f0f03fc
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3f233fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 182343457
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f7ffc00c03fc3ff3c31
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3fbffdf3f43fd3ff43f2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 182343477
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdfff3c3100c03fc3ff00f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f8ffefff83f20ff4ffdfff4cfe
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 182343537
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f10fc4c3d3ff3ffc00c03f00ff3c31
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
