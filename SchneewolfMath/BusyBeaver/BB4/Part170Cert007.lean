import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c366M : Machine 4 := unpackMachine4 10447365597
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x320cfc43ff1003c430fc0f3f003f133fc0ccf030fc0c0f0000c000f0033c000fc
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff2c33cb03f23fcc80f32c3ccb00f2c0cc83c323f0c80c320c0c8f032c30c8f332
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33c0c03c33300cffce3000cc3033f3380cce0f33830ce0f03800ce3c338f3ce
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcf00f3fc3cff033ccf0ff3c3fcccff0c3c030f30c3ccc0ff003c0c0ff303c0f0f
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 11727429217
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43cf03f3c000f10c3c0f0f0000c000f0303c00cf0
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0380f3233ccbcf32c00c8c03200f3433cd000cbc032
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c00033000c3003033383cce0033830ce3c338fcce
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0ff003c0f0f33c3c000f0f00cfc0300f0cc00f
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 11727509217
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc43ff0003c433f0000c0c0f03c3c00ff0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc803f230fcbc0320cff40ffdc00c8c0f2
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c368tll c368tlr
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3cc0cf0fc0fc00f00f3c33033000cf00303f38300e3c33833ce0ff380f03
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 14287389217
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0ec3340320038cce
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 14287397217
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300fcc0e03370cd00c8cce
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 14287469217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd00c8cce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 14287477217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f103c30f000c0c30f0c00f1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffccec00f03f00c8c0ec3f4cfdf3f4cce
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 14287501217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd00c8cce
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 14287517217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcfc4ff1ffc40f1c3c40f000c0c30c3c03f1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 15567365237
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c3103c70f1c030ccc00c00f0c3c3ccc
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fc323fc7ff100c8c0e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 15567365277
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c00f0c3c0c31
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcce000f003c038c0effc4032f0c8cce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 15567365297
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fc323fc7ff100c8c0e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 15567365377
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100cb3f1c3c43f13fc7ccc30c70f000c00f033300f1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c0ff003f338003030cf0efc3830e0038c0ecc38cce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15567365397
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7cf1c3c4cf10fc7ccc30c70f000c00f033300f1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccfcccef338c0e00cbc32f03b003
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15567365477
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133f3cfc00c00f0c3c0c31
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0effc4032f0cbc0e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 15567365497
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f133f3cfc00c00f0c3c0c31
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffccec00f03ff0c8c0e3fc7ff100c8cce
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 16847365237
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3300f1c3c400c00c00f0c3c00cc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc323fc7ff100c8c0e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 16847365277
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0e00c8c320038cce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 16847365297
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300fcc0effc403230c8cce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 16847365377
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1284a36474d917000001401e47506c01284a1e474d9171439b2800001e45c00014a1e474d9170000528d91d3645c00048e91d423654000052800001df203943940000077c800000024750743000000000000000c0000000247501c30000000074d91d4050015b2800001e45c
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5000000283800001647501ca0e39b2970000001c0943942000000070215b2970000001c08000000d91d4070248e50e0001df6d4400001400077db290000127508d984e4000001d4070c50100001274d91d421000000000000c5010000007507431404014a20000000702
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1313154983898075244) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4a191d42329980012380007914764a129774d91d3509284a5c01e474d4200529774d91d3508000000d91d41d4a0123941e47508ce8000016474d91d2a0004a191d36474a800056c000791d2a0000001e4750485923943800000141e39439b0001e474a8014a5c01e474d42
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x4a128d91d4178f0123940000073a4c000528d91d4177700001200791d390c000528791d4177701284a1e47505e3d439b2800000171f00014a1e47505c7ce50e5000000080339439b00000729f80005280000008030056ca0000005c7c000528d91d4171f
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 95382633826942) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1530971769358) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x91d3640001e491d42374d91d00791d91d41d3647501e475036474d1e474d91d407000007000000), (unpackWindows 14 4 6 0x4a139439b00015b39439401239400001248e50e00048e01284a50e6ca0056ca00014a000005000000), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1313154983898075244) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 3) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 95382633826942) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 3) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1530971769358) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16847365477
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0effc403230c8cce
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 16847365497
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7cfc03c70f103f30fc00c00f0c3c0cfc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffccec00f03ff0c8c0effc403230c8cce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 16847365557
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0effc403230c8cce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 16847365577
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf79a7ee5f700000003281879a7ee5f701069fb97dc6c9a7ee5f725e69fb97dc6dd4001fb53cd90007da02dd4001fb520d90007da0000000006000550007da09364001f6800029fb97dc
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x836e03f72aa4db80fdcaa6c9a0002478002800050e0001dcbe05805b80fdcaa6c900000e0bde680fbbc92a900000e0a1e680fbbc9041a03eef25b2680fbbc9979a03eef26eaa8000382
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672119721) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf79a03f659805b800756e879a03f659bdef772ff36041a03f659a5e680fd96687bddcbfcd810f772ff366cbddcbfcda4d9772ff360021dcbfcda0d9772ff36f365dcbfcda5ef772ff36
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8364001dbdfcd900076f797bc7ee5afdb2f1fb96bf87bc7ee5affdef1fb96bf00207ee5afcb750000a9f6dd40002a7c0550000403936e001d5bbcdb800756e9364000100c10f1fb96bf
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257944868206) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4182091226282) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1fa7ee40038000), (unpackWindows 23 3 5 0x1ef7a5ef43de6cbc087bcdbc9b7836e02dfcd949b283640043de6cbcd879ad934106b6ea2dd402a80028000), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672119721) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257944868206) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4182091226282) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 16847365597
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40320fc73f13fc70fc03c70f000c00f003f30f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 20687429217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf320cf3700320cfc400f100fc403cd0f3c0f0f0033c0c0f0000c000f00c3c0fcf0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3f03cfccf3f300fc03c3000ffc03f3f3380cce0f33830ce03c3800ce3c338c003
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 20687437217
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3c0fcf00cfc0f0f0000c0c0f00c3c00cf0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20cf340fcdc00c80ff1003c403f10cfc403cd
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030cf383fce3000c3cce0c03830ce3c338fcce
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30fffcf3ff00fc0f3f33cfcc0ff
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 20687509217
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff700320cfc40ff10cff40ff00ffc0f0f0000c0c0f00cfc000f1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc3fce3000c33ce0c038f0ce03f3bc03f
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 20687517217
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c8300e0cff433f103fc40ffd0ffc033f003fc0f0f0000c0c0f000fc000f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffcc00303f0c0fce00f3833ce0ff3bc03f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21967365217
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00f0c3c30f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00fc0effc40323038cce
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23247365237
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff300ccc3330f000c00f000303cc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bcce00c8cf2cfc4ff1ffc7cf2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23247365297
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff203fc700323c3c80fcc003c40ff0000c0c0f00cf3033f1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0ff38c0030c038f0ce0cf3bc03f
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23247365337
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103c3033cc0ff30ccf0000c00c30303c0cff0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc8fcf2c0fcb0f320ffc70032c30c8f0f2
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000cf3ce3ff38f0ce3ffc8300e0f038fcce
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3f33c0fc03ff30ffc0ff
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23247365377
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c00c803f103f3000f10cfc40ff000f300cf0000c0c0f000fc033cc
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0380f0e0cfc80ff20ffc83cf23f3c8f0f2003c830f2033c803f2
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3000fcc00303f383fce00f0cfcce00f380cce0c338f0ce0f33833ce
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff333fc03ff30ffc00ff303fccf3ff00fc0f3ff3cfc0cff
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23247365397
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f23f3c803f23c3c80ff1c00c80cf2003c433cc03f3003f0000c0c0f003fc033f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3fff3cffc03f03cfcc0ff3000c33ce0ff38f0ce0ffc8300e3f3380f03
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23247365477
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f10ff33fc00c00f0c3c0ffc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b00333cbcf23fc7ff100c8c0e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23247365497
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc8300e0cfcb00323c3c80ff20cfc40ffc003c40ff0000c0c0f00cff00ff1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfff0fffc33ff00ffcc3ff03fffc03f303fc3fce0cf380fce3000cf0ff
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 23247365537
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c833f103fc700320cff00ffc000c0c0f003fc000f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fffc03f303fcc3ff0cf383fce0ffc8300e3c338c003
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23247365577
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff203fc700323c3c80ffc003c40ff0000c0c0f00cff033f1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc3fce3000c33ce0c038f0ce03f3bc03f
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23247365597
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc83ff200fcb00323c3c833f20cfc40ffc003c40ff0000c0c0f00cff00ff1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc00ff303fcc3ff03f0c3fce3000c33ce3c33803ce03f3bc03f
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 24527365217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30fccec038c0e3338003
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1487685337
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c43cc0c300cc03c40f00fc033000c3030ccc000c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0ecfc8ff2ffc80f2c3c80320fc73f10cc83f2
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c3033f3bfce000ccce0f3bf0e0c38f0e033b3ce
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3c3030f0c3cf0c30f
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1487685537
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003c03f03f000c00f0c3c33f0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c803203c8ff1c3c43f1cfc7ff1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c408tll c408tlr
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fff3b003033f3cef3383ce303b3f23fcbff23338fce
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 2767733217
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd0c37cf1c3c4cf10fc40310cc433000c3030ccc00f1
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2003b3f233c83f23fc8f3203c8c320f340320ccb0f2
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cfce0f3b3ceff380cec338f0ef03830efc38cce
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 2767813217
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c43f000c00f0c3c33f0
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200c8c3203c80fd3fc7ff100f43fd
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0ecfc8ff2ffc80ce
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f3f3bfcec00f00f
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 7887685217
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee13aa9016bb84eaa6aae00109b80000000ca040006e132812d547dc26c2b551f709b0000000006000001f709b001547dc26c0aae00109b8
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa03eeea8002800050e00007ddd8580550007da2ad54084f3c4aa40000382ad6bb84eaa40550213cf12d54084f3c72ae0000382
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780323076777) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b551f776662ab8001ddbab5a9f7054e01547ddd998b551f77666000a7dc153805a9f7054eaab203eeea8aac801054eaab20041538b5a9f7054e
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9803ee17eb5500fbe43001803ee17caa600fb85f5654000390c05500fbe435654001f7c80550000403571c000207cb5500fbe43
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932925822830) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733500914602) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3ee000400038000), (unpackWindows 13 3 5 0x555c2ab95564aacd6b52d6a02d559556aa2d5402a80028000), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780323076777) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932925822830) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733500914602) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14287685237
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cf1f3c40f1cf30fccc3c4ccc03330ccc030030c0c000c30303cc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff0033f3bfce03fc3ce303bc0e3fcb0f20fcb3f2ffcb3ce
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14287685337
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cb00f2303cb0332c00cb0c32c3cc83fcc0f33033cc03c300030030c0030c0c33000f1
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33c0c03ff3300c0fce3000cc3030c038cff20ffc833f2c0fc8c3f2c3fc83c0e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14287685377
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7cddc59da6000091e00017b9ce0800066f7382000a000143992400003820000739ce080000003281000000006000ea80078642a900000e080005ce7382
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed0007643001c03e6b7c00766f9bea0154000100f4c9000040300017cdeee9da600f9bcad324001f28800280f9baa03b47cdf2c800700f0d56
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817045666) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x337c80f9be6e7cdf37bdee7b9ce739c0038000), (unpackWindows 7 3 5 0x76b4c9000e769802a80028000), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817045666) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14287685477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc8300ef03c833f2ccfcb00f1c00cb30fc000c030fc003c4c0f2
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffcc003f000c03fff3f383fce03f3b0fce33f3b3fce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14287685597
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803203cb0f23ff00f100c0c3c33f30f1
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3ce3fc8c0e0f3b003
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 20687733217
noncomputable def c417tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20acb2acaa882a0cab2aa32a832acaa82ab2cab2aa0002b2acaa80000000060000032ac1800001dab0600aa832acaa8
noncomputable def c417tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa81f7daa882b3dab2aa32acf6acaa8000a7df6aa32a876acaa8000bdab2aa0aa876acaa882a1dab2aa0aacf6acaa8
noncomputable def c417tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482332089000) c417tlll c417tllr
noncomputable def c417tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55956150000000ca0400055832810001b9d4a072ac9f7daa8caa07df6aa0aac9f7daa882b27df6aa00001f73ab8
noncomputable def c417tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159555956655655bed73040555595665541556559940556fb5cc1015556573055055595cc1565556573055056fb5cc1
noncomputable def c417tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117134869) c417tlrl c417tlrr
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244153432744) c417tll c417tlr
noncomputable def c417trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280fbbaa000bdab14380001f777160154001f688002800050e5415bed59955956fb56652a900000e08002b2ac50e
noncomputable def c417trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaacf6ac5562aa1dab155a0a876ac556caa1dab155a0acb2ac55682a0cab155b2a832ac5562ab2cab155b2acb2ac556
noncomputable def c417trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732345058646) c417trll c417trlr
noncomputable def c417trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500004032ab27df555a0ac9f7d556cab27df555a0a81f7d556cab3dab15580029f735562aa07df555b2a81f7d556
noncomputable def c417trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159500fbef7015403efb3c00700fb9df541403efbdd5056fb5833541556560cd59555958330155bed60cd5956fb5833
noncomputable def c417trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906755123) c417trrl c417trrr
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245452809558) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22934148709) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1f7d01f7bed6aca9f73ed58cab00038000), (unpackWindows 11 3 5 0x195660ac9559caa10540aa82b2a541402a80028000), c417t⟩
theorem c417tlll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlll.values = true := by
  decide +kernel
theorem c417tllr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tllr.values = true := by
  decide +kernel
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482332089000) c417tlll c417tllr (by decide +kernel) c417tlll_closed c417tllr_closed
theorem c417tlrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrl.values = true := by
  decide +kernel
theorem c417tlrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrr.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117134869) c417tlrl c417tlrr (by decide +kernel) c417tlrl_closed c417tlrr_closed
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244153432744) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trll.values = true := by
  decide +kernel
theorem c417trlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trlr.values = true := by
  decide +kernel
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732345058646) c417trll c417trlr (by decide +kernel) c417trll_closed c417trlr_closed
theorem c417trrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrl.values = true := by
  decide +kernel
theorem c417trrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrr.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906755123) c417trrl c417trrr (by decide +kernel) c417trrl_closed c417trrr_closed
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245452809558) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22934148709) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 20687757217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc80fcdc00c8c0f20ffc000f1000c033f003fc00ff1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0ff38c0030c03833ce03f380f03
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 20687813217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc80ffdc00c8c0f20ffc000f1000c033f003fc00ff1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc0030cf380fce0ff38c0ff
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 20687837217
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc8300e03ff70032303c83ff0003c433f0000c003f003fc00ff1
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff3000c0fc30cf380fce0ff3800ff
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 399693277
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f20fc8c0e03c40cd00c0c300030032
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 399853277
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f103340323cc000c00c0c300cc030c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0030fc8c0e3c3b303
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 399373357
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00333c80cd30c8ff20cc43cc00c400c00c0c3003300f1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 398253377
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030008c0e000c0f100c0c3000300cd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 399693377
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f20fc8c0e03c40cd00c0c300030032
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 399853377
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38032303b00303c400c0c3033000c0c303cc00cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 396813397
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000c0f100c0c3000300cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 397773577
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c380c2303b00303c403c0cf033000c0c303cc00cd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 398093577
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330383020308f0e033433c03c4f3000c0c3000f0002
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 398253577
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00cc0e3c38303033433c03c4f3000c0c3000f00c2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 399693577
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c83f230380f100c0c3000f00cd
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 399853577
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0c0cd0cf00f13cc003030c033000f00f2
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 396813597
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c00cc0e3c3b30303c403c0cf033000c0c303cc00cd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 397781397
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c0cd3008c0e00c40f100c0c30003000d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 397781577
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f3030308cc20334c023c08c0e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 397781597
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c33308c0e0334c023c08f0e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4238261217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f3008c0e000c00d033403100c0c3003c4002
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 8078261217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc02303b00303c400d00c0c3000c40cd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10638261217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f3008c0e000c00d033403100c0c3003c4002
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 11918261217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003cc02303800303c400d00c0c3000c40cd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 20878261217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300fcc0e0f34c02333800d03c43f133c003030c00f000c40cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23438261217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300800d0c340cd00c433100c0c303cc00f1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff303c30c03f3c3b0030308cc23038303
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 24718261217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1003430d3cc003100c0c300cc0331
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c3c30c03f3c3b0033c08cc2303b303
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 399381337
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c40031003c43330000c0303000cc000cc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c330e3000c303200c3400cd03334300e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 399381357
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00333c80cd30c8ff203c40310cc40cc00c0c300f3000d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
