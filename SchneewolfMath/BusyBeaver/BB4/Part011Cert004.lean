import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c367M : Machine 4 := unpackMachine4 814689467
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3303cc0f0f3f000303c000000c003c030c0
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f7f01cc04f01f307001f007cfcc3f0cfc0004301
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb332f0c8332fccbf3d00cb33df0f433d3cf7032
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fcccf3efcfbc3ec0f8c3eccf8c33
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 878689467
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303c8c3ef0f803200f4c3df0f7c32
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 942689467
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303c8c3ef0f803200f4c3df0f7c32
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1070689467
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303c8c3ef0f803200f4c3df0f7c32
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 21822689467
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4f03d00c043ffc000040f010c3f00fc00c0f3f0000000030000030033fc
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffcfffe3c3f8f3fe0c3fc03f203fc8f03203ff40032003c8f03e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 3905889487
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f30c03303cc0cc00f00000300030000c0
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc070013007c0133f3cfc3cf00fcc3f0001
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbf3d00cb0320cf733dfc0403dc0f4f3d
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcc3303fc0f3c0ff03c3c8c03f00ccc3
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 16705889487
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f3c3cf3030c0330303cfc033003c00c000003000f0000c0
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07c01c004c010c04cfcf3f00fc3cf3f3cc3f0001
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb032fcf4032f0c833dccf4c3d00f703df0f4f3d
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f330fcc3f0ffc033c0fcf203cb0f2300ff03
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 129889487
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00100c07303c000070001c0303c0c000000300000300303c
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c00f2c03cbc0f2c00f40032f0c04f301000f70032
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1473889487
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb30201e5e801651a00000002201bf16000a7938b98059d300116000a79097a0059468e5f99d3eeb0002674fbac25f99d3eeb00458000100000000004026c38000100000001660408b98059d30
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e2cea8fefcb8b3aa3f22e6000182f97e00595a20008016570b8b9800060b0008000162afcb8b28e515cd80000e0afc58b3a7cd0008000b2b40458b3a7cd012e2ca394497e00595a2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595043490973) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167401640010000), (unpackWindows 11 3 5 0x1cbf097e5f97012fc5cc8b9ae6cbf16022c0020000), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595043490973) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 4033889487
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x220100002bb880404480028dc2262015f0a24988057c28ac92000a3700025f0daa425657c36a900448000100000000004022a380001000000015dc425595f0daa4
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12a2be24deb2a8af89379564015d388898800050b9262000142c002000048a0008015d2eab248af86c50008000ae940448af86c54c540000e0895900574e2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311307213725) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x15f0015c0010000), (unpackWindows 11 3 5 0x1595404acab2256524c4898a62aac9202240020000), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311307213725) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 7873889487
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22010112000a791bc480029e423799d51b738998059d2800099d51b738de67546dce3799d3ee90002674fba423799d3ee900448000100000000004026a38000100000001660408998059d28
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1bc68b3ae536f2e2cea8fc0468b3ae53e266000142f8de00594ea2266000142c04b8b3aa3f000801653093350000382000800012280448b3a7cd4cd4000b2740020002ca56f122ce9f348de00594ea
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 11731457) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167401640010000), (unpackWindows 11 3 5 0x1c6f08de71332266de34046a66a6f1202240020000), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 11731457) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 9153889487
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd262015f0a0044b7128b400097c36a9131d5f0daa42262015f0a000000577100008dc36a900448000100000000004022a3800010000018935c4131d370daa4
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13150002b9d0008000ae940000002201000126b88040000aee2018e92000a370898e24dc6801137c4a2d23a4df128b40112000a373498e24dc68
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2449397065908) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2624d4ba0008015d2e931d5f126d54c540000e08002000048a0008dc49b5531d37126d58e9326e1b140448af86c58e922be1b140025f126d5
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8988af8d4bd2622be352e3aa8af8937226326e352f498c9b8d4b012b26e24de3aac9b89374c74015d388898800050bd262000142c04a8af8937
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313557763298) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18465130181) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x15f126e002bdf126e2589340010000), (unpackWindows 8 3 5 0x4c75a4c4898a62a8e9202240020000), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2449397065908) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313557763298) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18465130181) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 11713889487
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4a381b7205855e8e06dc816004a309b7205828954009b70a000007206dc4855e8c26dc816000046dc3592425529b70d6490010900000200000000000080152870000020000000009b404042550026dc28
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x42426dc3555528909b70d550000206dc1004954a00009b1d0001000026c94a2557206dc78000000002100552896dc8156c54a24000255b001096dc8156c10955c81b71e0000009b40401
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1138166371692) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x425500000a0b289540000282c00047206c97200010009b2508954a0026c97225529c81b25c800040000090a00049b7168ce8955e6dc81b8d54a2606dc355400126dc81b8d2552800001c08955e6dc5a33a
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1095606dc2a0ca25581b70a8325529b716399c425509b70a832895426dc2a0c011981b7163754a6606dc58dc011909b7163710955c58e78aca25571639e2b54a6426dc58dc00046dc58e67
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1902350867) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1140342590805) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x6dc8206dc09b71c81b0026db716000080000), (unpackWindows 9 3 6 0x955e28954425500048954a54a240109000100000), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1138166371692) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1902350867) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1140342590805) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14273889487
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303c033f000c0000003000cc000f0c0
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc00f23c00c0032000f7c03d0ccf7c032
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 16833889487
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x403013f3f00cfc0f3f3fcfc0c0f0f0c0fc303300000000300000303f03c
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc00ff0f23c00c333f003c80032f00c8f33df00f4333dfccf4f0f2
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 20673889487
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4303c033f000c0000003000cc000f0c0
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc00f23c00c0032000f7c03d0ccf7c032
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 21953889487
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2262015f0a00025f0daa400098db6a900026f6daa4000189b5c400006e6d710000000004022a38000100011200004000000057710
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x448af86c500002bb88053150002b9d0008000ae94000000220101138dce2d0044ef738b40112000a3700004dae201
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18487523508) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e6d4ba4c540000e08002000048a000989b52e800263736d501138dedb14044ef7b6c500097c4db540026f736d5
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x898ef7bdcf22622be373c898df1bdcf22638def73c04ae37b9b72262000142c04a8af89b7012b7c6e6dc04aef7b9b7
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537228474) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18487555781) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef78deef8d8af800afbdcf1b9df13dcdb89b40010000), (unpackWindows 5 3 5 0x11314c5402240020000), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18487523508) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537228474) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18487555781) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 257889487
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c07303c000070001c0303c0c000000300000300303c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0033c00fc0f20000f0003000c800f23cc04003dc00f700f2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 385889487
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03d00c80f230f00010000c000300301
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 3009889487
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303013000403010000700fc303f30001cc0f0c0c00c0f000c0000003000c030000fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f303c800f2c03c8f003000c8303dcc0f4003d0cc073301c00f70032
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 4289889487
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf73013c07001c3f00010c04f3c3300c3c03000003000f00c3000fc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ff00c0f2c3cbf030cc8032c0cb33d30f433d3cf7332
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17089889487
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc0330fc03200f4c3df0f7c32
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 517089487
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330130043010004c3c3cf3001c300f000300c000003000cc00cc0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330380f2c3c8f0e0cc8032c0c833d00f703dccf7332
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 520289487
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c04001c00730130f30c03300f000000c000300f3c
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33c38c0e0c3bc03c3c833203cb33dc0f433d00c800e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 523489487
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0403d0c04001c00730130f30c03300f000000c000300f3c
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf0ec3c8c0ef00c332ccc80320cf733dc0c80f2
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 533089487
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03003803203c8c0e0c04c3c00040c00000c0000f003d
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 536289487
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00c03d00c80f230f00010000c000300301
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 539489487
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0300c80f200380010c040c00000c0030f003d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 558689487
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c03d00c80f230f00010000c000300301
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 3137889487
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030100007000130004c0c00c0f000c0000003000c0303303c
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300fc03c8c0f23c00c0032c00c8003d0cc073301c00f400f2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 4417889487
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0403d0c04001c00730130f30c03300f000000c000300f3c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff03c3cbc03f30c332ccc80320cf733dc0c80f2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 17217889487
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc0330fc03200f4c3df0f7c32
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 22337889487
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3ff00010c04c3c33f00c00000c000f003fc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f2f00c0320ff4ffd03c8c3f
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3265889487
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30001f000730fccc0f030fc0000700c0f0303f00000000300000300303c
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c03f00f2c00c800f2f03cb003d3c0f4f301c0c07c301000f40032
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4545889487
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070010c0730133f3cfcfcf00fcc3f0001
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff0cff33ccc80f2c3cbcf3
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 17345889487
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cbc3330fc03200f4c3df0f7c32
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 2049889487
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf303ccc00f3000cc03c303f0c03330030c030303c0c0cc0000000f000030000030330c0
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c007fcfc000073cfcf33f03cfc3f3f00cfc3c3f3f0fc0ccf3fcc00c0f3303ccccf0ccfc
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf7333d3ccf7c33d00cf4c33d0ccf7c03d000f4c03d3cc0403010cc073301fcc07f03d
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30fccc3cf30ffc03cf0f33f3cc330ff33c80cf2333c8c0f2f00c800f2f03c8f033
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4609889487
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff300303ccf3000cc00f300fcc03c30030c0cc303300000000300000303f0c0
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc0f3f33cfcff3f00cfc333f0f0fc0ccf3333cfc3f3ccfc
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32f00c8f33d0ccf7333dfccf4033d30cf7c03d000f4c03dfc0f7c33d
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3c330f3f3cff00fccc3fccf23c0cc0cf2303cbc0f2333c8f0f3
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 5889889487
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cff300303ccf3000cc00f300fcc03c30030c0cc303300000000300000303f0c0
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3dfc004030100004fcfcff3f330010f3f0ccfcf33f3f0fcf03f0f0fc033f33cfc
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2f00c800f2000c8f33dfccf4c0320ccf4c33df0cf7f03df00f7303d00cf7333d
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3f300ffc03f330ff33ccf0f3333ccc0f3f00ccf033f03ccfcf3
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 9729889487
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fc4be1b6cc0113986db33fc4c2949bc9ff90a3ee90044c2949bc0112f86db3000000598104cd60166040044800010000000000401643800010000014a3e040002428fba4
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44be147b5ff12f851ed48998b30dad9ac8000b2740020002ca5e2662cc36b40000002201000147c080533fd28f8700112000a793fc480029e44cd600008040000b30201
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4382181668556) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200594c29ff80165308002528f4c29ac80000e08002000048a9ff94a3d30a7fe42947dd226747c37f533f8b30e51ff139851ed533fd1f0e5100090a51f77899d1f0dfd
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8968b30a6fe25a2cc29bc896d1f0a6f22679853f4f899e614fd3e25b47c29bffcbe614a3f2266f853f4ffcbbe14a3fe266000162c04bbe14a3f012f98528ff899be14fd3
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590960657803) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18494867381) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5985299851f0a0b30a3e14a3c0010000), (unpackWindows 10 3 5 0x133fcffce26644cd335ff89011335900020000), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4382181668556) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590960657803) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18494867381) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 12289889487
noncomputable def c407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x13927002622384e49db41888e042556225df2c1095428977cb042554225df2c1095628977cb000000026d0102552c009b40400109000002000000000000800b1070000020000001b421080042550025df2c
noncomputable def c407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x139278988a2604e49c28a2898139270988a2604e49c00a2898139276d08a2604e49d0622898139270000a2604e49c26d0898139278a2622384e49d089888e139276226223800425b4213551392789b42260
noncomputable def c407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 344314813489720) c407tlll c407tllr
noncomputable def c407tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x421084010000026d01004954b000004010004d889b424000138a26d0900000000021004010989b415840004c289b424001090000956c4e49d88a2898139278a28a2600042426d0561000134226d090
noncomputable def c407tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x954b6228976d2552e28a25db4954b0a28976d2552d06225db4954b8988976d2552d08a25db4954b0028976d2552db4225db4000089b4214d0001000026c94425509b4212d2552c00025db4954b0988976d
noncomputable def c407tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372476743818013) c407tlrl c407tlrr
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 344315753177696) c407tll c407tlr
noncomputable def c407trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x4e48a289b9d54b1000001c0804e442289b9d0139226226e7404e40a289b9d0139188a26e7404e46d089b9d0139026226e7400138983a4710004c260e91c400134183a4710139000a26e7404e441889b9d
noncomputable def c407trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x425500000b0b00000e39c4c4c04e48a26273a0139108989ce804e46226273a00010009b250804e40026273a01391b4189ce804e44183a73a00011b421242804e40983a73a01392260e9ce804e40a26273a
noncomputable def c407trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179871498) c407trll c407trlr
noncomputable def c407trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x955f0028985f2557db422617c010989838e5710956289b2d0c010909838e572557c0002617c42550a26cb4310955089b2d0c01096d060e3700011838e709c000441839c2710954009b2d0c42556226cb43
noncomputable def c407trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x424d09b418871093626d0621c425562260e7f10954289839fc425542260e7f10956289839fc955f6228985f2557e28a2617c955f0a28985f2557d0622617c955f8988985f2557d08a2617c425500260e7f
noncomputable def c407trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164235414378591) c407trrl c407trrr
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1625756435) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 83229910129) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 6 0x228a26228908a20a28a26224188826226d08800a26d086289b6226d089b0a26c009b8a26188984226028986d060009889b4026d089839060e09839838e000080000), (unpackWindows 8 3 6 0x139042550004c954b0042552c4000100000), c407t⟩
theorem c407tlll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlll.values = true := by
  decide +kernel
theorem c407tllr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tllr.values = true := by
  decide +kernel
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 344314813489720) c407tlll c407tllr (by decide +kernel) c407tlll_closed c407tllr_closed
theorem c407tlrl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlrl.values = true := by
  decide +kernel
theorem c407tlrr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlrr.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372476743818013) c407tlrl c407tlrr (by decide +kernel) c407tlrl_closed c407tlrr_closed
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 344315753177696) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trll.values = true := by
  decide +kernel
theorem c407trlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trlr.values = true := by
  decide +kernel
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179871498) c407trll c407trlr (by decide +kernel) c407trll_closed c407trlr_closed
theorem c407trrl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trrl.values = true := by
  decide +kernel
theorem c407trrr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trrr.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164235414378591) c407trrl c407trrr (by decide +kernel) c407trrl_closed c407trrr_closed
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1625756435) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 83229910129) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 14849889487
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc033f03cfcff3f0f0c0fc303300000000300000300303c
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f003c8f0330ccfff33d000c8333d000f7c03d3ccf7c032
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 17409889487
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30100007f0013f3f00cfc0f3f3fcfc0c0f0f0c0fc303300000000300000303f03c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc0cff0f23c0cc333f003c80032f00c8f33df00f4333dfccf4f0f2
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 18689889487
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc040001fc004fcfc033f03cfcff3f0f0fcfc300303c0030000000c00330003c303f0fc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfc333f3ccfff0f3fc0ccf0f3fc0fc00f2000cbc0323ccf7c03dfc0f4333dfccf4f033
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 21249889487
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1fc004fcfc033f03cfcff3f0f0c0fc303300000000300000300303c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f003c8f0330ccfff33d000c8333d000f7c03d3ccf7c032
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 22529889487
noncomputable def c412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cfc30003c003f0000c0000003000cc000f0c0
noncomputable def c412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3f3f3fcfc00ff00cfc0c3f0f0fcfc3f03cfc
noncomputable def c412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c412tlll c412tllr
noncomputable def c412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0100007f00100c04fffcfcff00ffc0fff3fffc
noncomputable def c412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4f33df00f7f03d0ccf7f33d
noncomputable def c412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c412tlrl c412tlrr
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c412tll c412tlr
noncomputable def c412trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd3cff7f3fd03ff403fd0f3f4fcfdff3f433fd
noncomputable def c412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc03f203fc800f2ffff40032f00c80cf2
noncomputable def c412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c412trll c412trlr
noncomputable def c412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffccfc30ff3c3fc333f3f3ccf03ffc0fcf33f
noncomputable def c412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffcf3ff3f3fffcff0cffff3ff
noncomputable def c412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15615) c412trrl c412trrr
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c412t⟩
theorem c412tlll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlll.values = true := by
  decide +kernel
theorem c412tllr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tllr.values = true := by
  decide +kernel
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c412tlll c412tllr (by decide +kernel) c412tlll_closed c412tllr_closed
theorem c412tlrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrl.values = true := by
  decide +kernel
theorem c412tlrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrr.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c412tlrl c412tlrr (by decide +kernel) c412tlrl_closed c412tlrr_closed
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trll.values = true := by
  decide +kernel
theorem c412trlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trlr.values = true := by
  decide +kernel
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c412trll c412trlr (by decide +kernel) c412trll_closed c412trlr_closed
theorem c412trrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrl.values = true := by
  decide +kernel
theorem c412trrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrr.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15615) c412trrl c412trrr (by decide +kernel) c412trrl_closed c412trrr_closed
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 25089889487
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f3fcfc033f0f0fcfc3f03cfc0c0f0f0c0fc303300000000300000300333c
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd0cff7f33d0ccf4f33d0c3f4003df00f7f00103ff0000100c07f03d
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccfc30ff0ccfc0ff3fc0fcf33f3f3ccf0333c3cc00f2000cbc032033c803f3
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffff3ff0fffffcff00ffc3cfffc3fc0cff3f3fc33ff
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
