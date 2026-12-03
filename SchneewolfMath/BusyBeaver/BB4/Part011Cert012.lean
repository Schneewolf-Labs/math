import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c353M : Machine 4 := unpackMachine4 910689467
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x100c0730fc3c3f3f0fc00300303c000003000fc00030fc
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff00ef00cf30333c0c800f23c0f7f03d000c8f00e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1102689467
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3c0c00c0f000c0000003000fc00300c0
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x307c3013cc040301cc3f00001c00070301
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c800323c0cb003df0304f0c1000f4f03d
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc0033c00cfc00ef03c8000ec0038f00e
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1166689467
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c040fc33f3cfc0300c3c0000c00f003c3c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2303bc0ef0c80f230f7c3d00c8cf2
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 2590689467
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070010c0730133f3cfcfcf00fcc3f0001
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332fccbf3d00cbc320cf733dc0f4c3df0f4f3d
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff038f0ec3cbcf2303bf0e
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15390689467
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04001c004cfc03f30fcf3f0c01
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33200cb032f0cb33d3cf7c3dc0f4c3d0cf7f3d
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fff0e00ff03f303bc0e03cb0f2f3c8f0e
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 21790689467
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010c0f030fc0000400c0000003000fc00003c0
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f003c803f23c0380032000f4f03d003f4f032
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 110689467
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f3c3cf3030c0330303cfc033003c00c000003000f0000c0
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07c01c004c010c04cfcf3f00fc3cf3f3cc3f0001
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032fcf403230c833dccf4c3d00f703df0f4f3d
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30ff3ef0f8f3ef00ccf2f3c80f23ccbf32c3c8c3e
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 174689467
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3303cc030f3f000303c000000c003c030c0
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403dcc04f01fc04001c004cfc03f30fcf3f0301
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0c8332fcc8f3dfcf433d30f7c3dccf4032
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcfbc3e00f8c3e0cf8c03
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 238689467
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3303cc0f0f3f000303c000000c003c030c0
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3c07f0100f70010c07cfcc3f0cfc0007301
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f20ccb332fcc8032c0c8f3d0cf733dfcf7c32
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcfbc3ec0f8c3eccf8c03
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 302689467
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3c0c00c0f000c0000003000fc00300c0
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c040301c0c040001cc3f0f0fcfc3f30001
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c362tll c362tlr
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00f0003f000ff03ef03c8f03e0000c00f2000c8f0323c0f7f301000f7003dfc0f700f2
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 430689467
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x40fc33f3cfc0300c3c0000c00f003c3c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ef0f803200f4c3df0f7c32
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 494689467
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ef0f803200f4c3df0f7c32
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 558689467
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ef0f803200f4c3df0f7c32
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 750689467
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f00c00000c00f000c3c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303c8c3ef0f803200f4c3df0f7c32
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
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
end SchneewolfMath.BusyBeaver.BB4.Part011
