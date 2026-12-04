import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2484M : Machine 4 := unpackMachine4 10277853597
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffc33f3c3cfcf3cfc3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cffe3cf8cfe333c33230f83fd0fc4cfd3ff433e
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 23076253597
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc3ff3c3cfcf0cfcfcc3cf000c3c300cc3ff0
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fe33fc3ff0f08c3e03c4cfd3ff4f3e
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 23077853597
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c300fc0cfc
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8cff0ffccfe33f43f230f83fe
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 1059941217
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f008c3e3ff7cfd0ff7ffdf0f7c3103c4cf000c3c30f3c0cfd
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 21667941217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7cf000c3c3033c3c31
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc23ff7ffdf00bcc2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 3811941217
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d03f70fd03c70f100c3c30f0c4c3d
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3f008c3ec0cfcf3
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 11491941217
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f7c3d33f43fdf0c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f333cfcf30f3ff3ec0cc33e0c08c3e3cf80f3
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 16611941217
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ccc3ec0cfcf3f3f7c3d33f7c3100c3c3003c7c02
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 23011941217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff7f3fd3c3f7f0fd0cff4f03dfc0f7f031000c0f030003c430fd
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0f3fc3cc33fffc008303e0fff4fffdffff7c033
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 2) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 1060261297
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c0cf0c7cf000c3c3033c0c0c
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230f8ffd33f7cfd0ff7ffd
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 1188261297
noncomputable def c2494tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c03c33f00c0cc30f30c3cfc0fff0000c0f03003cc0f00c
noncomputable def c2494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f03d0c3f7f0fd003c40cf13fc33ff0cfc0c4f03d
noncomputable def c2494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2494tll c2494tlr
noncomputable def c2494trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc23ff08f3c2fcf080fc23c30bf0c23fff7fffdfc00833c2
noncomputable def c2494trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff3f3fccc3f3f0fcc0ff3303cfc0f30c0f83f3ef00cc03f3
noncomputable def c2494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262082) c2494trl c2494trr
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2494t⟩
theorem c2494tll_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tll.values = true := by
  decide +kernel
theorem c2494tlr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tlr.values = true := by
  decide +kernel
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2494tll c2494tlr (by decide +kernel) c2494tll_closed c2494tlr_closed
theorem c2494trl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trl.values = true := by
  decide +kernel
theorem c2494trr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494trr.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262082) c2494trl c2494trr (by decide +kernel) c2494trl_closed c2494trr_closed
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 1316261397
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4c0c00c3030f0c3c0c
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3e33f7cfdf00bc3e
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 3876261397
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f800f303f00233f7cfd000bc02
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 7716261397
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a03281016e0001234b748000281000a6752570002e9d495c0000000ca04b7499da7342dd3a769cd000052501800000000060005580001802dd20019c50055ba92cc0
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e033a89c05bbb4ea27ba5a033b54ae96bb4ed520000ea4a05ee928000302000a0001638b74e9d46c9000b4966eb4b7499d46c9016eea49394002d25058e
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103917) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x34ed19dad3a86751d495250769c03380030000), (unpackWindows 4 3 5 0x16e5ba40028000), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103917) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 10276261397
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3033c0c00c0c30f0c3c31
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f800f303c03ef3f4002f008c3e
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 14116261397
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0203f4cfdf3f4c3e
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 15396261397
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3e03c4c31f0c4c0c00c3c30f033c3d
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 21796261397
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc0233f7cfd30fbc3d03c4c3df030030f0c0c0cf0c40fd
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 23076261397
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7c3dfcf40f1f0c7f31f3c4f0c3033c0cfcc0030f0c0330f3c3f0c
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfefcf80fef3fbc3ef308c3efc08ffdfff7c020308f3e
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 2596261597
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c40f1c3c7c3c00c3c3030f0c31
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fc02f0f4cfdf3f4c3e
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 3876261597
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d30f3c3c00c0c30f0c3c31
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00fb03e33f7cfdf008c3e
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 7716261597
noncomputable def c2505tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1575b57b21bf7d6d5ec8fed36acaad0055c6d5ec86fdf1b57b23fb480068946fde00032600005ab21800000000060005580001802ed2001a250bb4dab2ab4
noncomputable def c2505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dabddad4b7e00676f40005643281017600012340028003dad2ed20000a07fb480002814b7e68dabb0002cab6aec4b7f2adabb00000003281
noncomputable def c2505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698575596) c2505tll c2505tlr
noncomputable def c2505trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ff75b553d7692800030201771b553d5bfdc6d54f501775b553d769680d1fd9da5b5957f64bb4cab66d52ed268d9b57fb49a366d5fed32ad9b55bfd80004e5
noncomputable def c2505trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3696c6d597fda5b5b565fdbfd80d1b2701775956c9dbfdd655b2700011b5645c00056d5917000b6ac96392df80067c64b7f6ac9f5805d80d1b27
noncomputable def c2505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2505trl c2505trr
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1297041055165) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4ab6346d5b5636ad655b56403440030000), (unpackWindows 8 3 5 0x4b7edfec05ded2dfed25da40028000), c2505t⟩
theorem c2505tll_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tll.values = true := by
  decide +kernel
theorem c2505tlr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tlr.values = true := by
  decide +kernel
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698575596) c2505tll c2505tlr (by decide +kernel) c2505tll_closed c2505tlr_closed
theorem c2505trl_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trl.values = true := by
  decide +kernel
theorem c2505trr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505trr.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2505trl c2505trr (by decide +kernel) c2505trl_closed c2505trr_closed
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 2) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1297041055165) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 8996261597
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf7f0f10c3c4f0f13c0f7f03cfc0c7f030000c0f0303c0f000f1
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c0fbf03e0c33ff0fdfc00830fd3ccf7f33d3c3f4303e
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 10276261597
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7c3dfcf40f1f0c7f31f3c4f3c30f3c3c33c0030f0c3f30f3c3f3c
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3cfbc3e0cfbf3ef308302fc0bffd0ff4ffdf008c3e
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 14116261597
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fbcfdf0080fff0f7c3103c4c3c00c3c30f0f0cfd
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 15396261597
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff008cfdf3f4c3e30f7c3103c4c3c00c3c30f0f3c3d
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 16676261597
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fbcfdf00bc3ef0f7c3103c4c3c00c3c30f0f0cfd
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 21796261597
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f1f0f7c3c00c3c3030f3c31
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33f80ff33ffc020ff4ffdfff4c3e
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 23076261597
noncomputable def c2512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c2512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff1f0f7f3dfcc40f13ff3ffcf0c7cf1
noncomputable def c2512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2512tll c2512tlr
noncomputable def c2512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3efc0bcc23ff7ffdf0083c2
noncomputable def c2512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80fff3f83fe3ff8cff
noncomputable def c2512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2512trl c2512trr
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tll_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tll.values = true := by
  decide +kernel
theorem c2512tlr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tlr.values = true := by
  decide +kernel
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2512tll c2512tlr (by decide +kernel) c2512tll_closed c2512tlr_closed
theorem c2512trl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trl.values = true := by
  decide +kernel
theorem c2512trr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512trr.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2512trl c2512trr (by decide +kernel) c2512trl_closed c2512trr_closed
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 5092741217
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33cc33f0cf03ef00803e30f8c0f
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 6180741217
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7cf000c3c3033c3c31
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fc020ff4ffdfff4c3e
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 6308741217
noncomputable def c2515tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330bf0023c30bf0c2003c4f03d000c0f030fc0c430fd
noncomputable def c2515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fff08303ef00cc3fc23cf0bf3c203f08ffc2
noncomputable def c2515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2515tll c2515tlr
noncomputable def c2515trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff330fcfc3f303fcfccf3303cfc0f3333cc03f3
noncomputable def c2515trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f03c3c3f0f3fc3cf30f3c03ff00f0cc3ff30f
noncomputable def c2515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c2515trl c2515trr
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2515t⟩
theorem c2515tll_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tll.values = true := by
  decide +kernel
theorem c2515tlr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tlr.values = true := by
  decide +kernel
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2515tll c2515tlr (by decide +kernel) c2515tll_closed c2515tlr_closed
theorem c2515trl_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515trl.values = true := by
  decide +kernel
theorem c2515trr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515trr.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c2515trl c2515trr (by decide +kernel) c2515trl_closed c2515trr_closed
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 7716741377
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f4f03d3c0c7f031003c4300c3c030f030000c03030fc0c3f00c
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03c303e3c0fbf03efc3f7f002003f430fd3c3f4003e
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 7716741577
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f031003c4f03c000c0f0300c0f3f03c
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0fe3c03c30fefc008303e003f8f0fe
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 10276741217
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e303c03ef3f7c0230f80fd30f7c3df0c403030c3c3003c4cfd
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 11940741217
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f008c3e003fc3d33f7c3100c3c3003c7cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 12708741217
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7c3dfcf7cfd03c7c31fcc7f3000c3c30f3c3cf1
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303c333003fc0ffcfbc3e3cfbcc2fc080c230f8033
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 20516741277
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f130f7cccf0c40f103330cc00c0c30f0c0ccc
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff03e30f8c3ff3f7c0203f70fd33f403e
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 20516741297
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f7f03dfc333f031003c7f0f00c33030f0000c0f0303c3c0f0cc
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f0c0f8c03ff00fcf3fdfcff403fd3c3f7f0fd0cff7f002
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 20516741377
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d0c3f400f1fc333f0313c0f7f0f00c33030f0000c0f0303c3c0f0cc
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fcf33e00cf8333efccfbf3fdfc00833fdfc3f403fd3cff4303e
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 20516741497
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff008cfdf3f4c3e03c7cfcf0c40fc00c3c3033f3c3d
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 20516741577
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f031003c4f0fc000c0f0300c3f3f0fc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fff3fe3c0fc33fefc008303e00ff8f3fe
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 23076741237
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f133c7cf13033c0c00c3030f0c3c31
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30ffc3ef3f7c0230f80fe
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 23076741257
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9480002810000000ca079799a2ce6c9f1e68b39b00599a2ce6c2e520000a06f998006e44001e68b39b397f8000a980000000060005580001802e66001b911fc79a2ce6c
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9f2e0000c08002800058e7f2e00573f67cb8015cfdca4a0000c08b3e00d1bb1bcf80346ec40fe00d1bb1ccf80002e640028003cade3f80346ec797c80004d5
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830280845) c2527tll c2527tlr
noncomputable def c2527trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27cbc59b9e6016603459c8002c59b9e6bcf9166df7b33e459b7de7f2f166e7980fe459b7dee3f9166df79fcb8006fc60172034669b97c80d19a69f2e001bf18b3e459b7de
noncomputable def c2527trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcf8001a37f33e00068df017268b373f97c9a2cdcf2cf8001a37c0029a2cdcf7f2e68b373cb9480068972e6603459caf9980d1672be52001a25e7cb9a2cdcf
noncomputable def c2527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3949625939570) c2527trl c2527trr
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72988566) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a268b00030000), (unpackWindows 20 3 5 0xccf979f0b3e71fc03f9cbe405ccf977f2f7cccb99f2f301673e3dfc7800fbe525ca40028000), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830280845) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527trl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trl.values = true := by
  decide +kernel
theorem c2527trr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trr.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3949625939570) c2527trl c2527trr (by decide +kernel) c2527trl_closed c2527trr_closed
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72988566) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 23076741337
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4c0c00c3c300033c0c
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef3f7c0230f8cfe
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 23076741357
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0c40f100f7c0c00c3c303030c31
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcc3e33f7cfdf0080fe
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 23076741377
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3033c0c00c0c30f0c3c31
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f30fbc3ef3f7c0200f80fe
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 23076741437
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd03c7c3df0f0030f0c0c3cf0c7cfd
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 23076741457
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd03c7c3df0f0030f0c0c3cf0c7cfd
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 23076741477
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd03c7c3df0f0030f0c0c3cf0c7cfd
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 23076741537
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c31f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230f8cfd0fc7c3df3f40fe
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 23076741557
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f7c3c00c3c3030f3c31
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef3f7c0230f8cfe
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 23076741577
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfe30fc0fef008c3e33f8cfd03c7c3df0f0030f0c0c3cf0c7cfd
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 24484741217
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd03c4c3d00c3c30f0c7c3d
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff008c3e0f0c0ff
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 24740741217
noncomputable def c2538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c7f031003c4f3f0000c0f03003cc0fff0
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff43ffd3fff4f3fdfc0f430fdfc3f7f3fd
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2538tll c2538tlr
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffff0ff0c3fcf0ff3c0fc303e0fcf80fc3fc0fc03ff
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2538t⟩
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tll.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlr.values = true := by
  decide +kernel
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 24804741217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30ff08303e0f30bf0020c30833c23c0f40f31003c7f031000c0f03000cc430fd
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0ffffc3fc30ff3c3fc033f3c0fff03f03cfc03ff
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 24868741217
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8320c0800280039b59aca0000c0800000032810000000060005680001802cd60000a04059800058d
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa67c633c0003e317970166033e2bc000462f403000a0001a3800019064030000f41900cb358006797
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73302786) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f1899f18c5e033e2f420c87a0c64180030000), (unpackWindows 4 3 5 0x16659ac0028000), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73302786) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 25124741217
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bcfd3ff7ffd03c7c3d00c3c30f0c4cfd
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 25508741217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3303fcc303e033080fc200cccf03d0c3f7f031000c0f030003c7f002
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 421541537
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33f8ffe33f7cfd03c43f1f0f7c32
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 421541577
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333fbcfe30fbcfdf0c80fef0f7c3103c4c3c00c3c30f0f0cfd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 1061541337
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbab631d0bd58000281eae35d57530bd5eabab44eae29d57530056db187d8017a9d5b0b0bd5813ab14eaca0027470000631618000000000600056800018000016c62c5005ed756c2c
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c6604eab6d719eabaadbeae35d5a788002e31668eeae29d5a7896538000483eaca0000e0805edb185bd2f57ab623840028003eb500018b0ca0405e800058d000b8c3fad4002800068e
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1aae809d5b18d5b15d593ab6316aeaa9d540048000), (unpackWindows 6 3 5 0x5ef5712f57d5940028000), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 1061541357
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7ccc00c3c303333c31
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0fbcfd3cf7f3d33f7c32
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 1061541377
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df3c0ccc00c3c3033c3ccc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cf8f3efcfbc320ff4ffdfff4c3e
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 1061541537
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfe3ffbcfd0fc7c3d33f7c32
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 1061541557
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e3ff7cfd0ff7ffdf0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 1061541577
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe30fbcfdf0c83fef0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 1189541537
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3f8ffef3f7c320fc7c3d33f4c3e
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 10213541217
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3df3c7c3d0cf40f100c3c30f0c4cf1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3e33f7cfdf0cbc3e
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 11493541217
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf3c3c3100c3c3033c00f1
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffcfbc33333c33efff7c3230f8f3e
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 23013541217
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c8ffdfff4c3ef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 20517861297
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cccf0c7cf000c3c3033c0ccc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3230f8ffd33f7cfd0ff7ffd
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 23077861297
noncomputable def c2556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc0cf30f3ccfcf30f0cc000c0f03003fc3f0cc
noncomputable def c2556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23c0f430fdfc0c800f13ff33ffccfc0c40ff1
noncomputable def c2556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2556tll c2556tlr
noncomputable def c2556trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fe3ffcbfff20c0f80ff20cfc8f3f2fcfc83ff2
noncomputable def c2556trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03fff00fcc0fff03fcc3ff
noncomputable def c2556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2556trl c2556trr
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2556t⟩
theorem c2556tll_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tll.values = true := by
  decide +kernel
theorem c2556tlr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tlr.values = true := by
  decide +kernel
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2556tll c2556tlr (by decide +kernel) c2556tll_closed c2556tlr_closed
theorem c2556trl_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556trl.values = true := by
  decide +kernel
theorem c2556trr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556trr.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2556trl c2556trr (by decide +kernel) c2556trl_closed c2556trr_closed
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 1317861397
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf133330f0f033c3000c303003c3ccc
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ff3f8c0f0c3cc3ef0fbcfdf0f4cfdf0c8cfe
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 2597861397
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc3ef3f7c320c3fc3d03c70f1f330030f0c0cccf0c4cfd
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 3877861397
noncomputable def c2559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030ff0ffc3cf000c3c3033c03f0
noncomputable def c2559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f1f333fccf0c43f1
noncomputable def c2559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2559tll c2559tlr
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f33f8ffef03f3f2c3c83f2f0c8ffdfff703203c8c3e
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2559t⟩
theorem c2559tll_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tll.values = true := by
  decide +kernel
theorem c2559tlr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tlr.values = true := by
  decide +kernel
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2559tll c2559tlr (by decide +kernel) c2559tll_closed c2559tlr_closed
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 7717861397
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a03281016e0001234b748000281000a7752570002edd495c0000000ca04b749ddb7342dd3b76dcd000052501800000000060005580001802dd2001dc50055ba92cc0
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e03ba89c05bbb6ea27ba5a03bb74ae96bb6edd20000ea4a05ee928000382000a0001638b74edd46c9000b4966eb4b749dd46c9016eea49394002d25058e
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103917) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36ed9ddbdba87751d49525076dc03b80038000), (unpackWindows 4 3 5 0x16e5ba40028000), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103917) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 10277861397
noncomputable def c2561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333cccffc3c0cfc33f3003c3c3000c0c303cc3cf0
noncomputable def c2561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7ff130f7c3d03c7cf1ff33c31fcc43f1
noncomputable def c2561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2561tll c2561tlr
noncomputable def c2561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbf32f3cbff2fff403233f7cfd3ff7c32
noncomputable def c2561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff3f8ffe3cfbf3e33fbffe
noncomputable def c2561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2561trl c2561trr
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tll_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tll.values = true := by
  decide +kernel
theorem c2561tlr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tlr.values = true := by
  decide +kernel
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2561tll c2561tlr (by decide +kernel) c2561tll_closed c2561tlr_closed
theorem c2561trl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561trl.values = true := by
  decide +kernel
theorem c2561trr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561trr.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2561trl c2561trr (by decide +kernel) c2561trl_closed c2561trr_closed
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 14117861397
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df333c3103c7cf000c3c3033c0ccc
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30f833f3cffffdf3f43fd3ff7c32
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 15397861397
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7ccc00c3c303333c31
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e33f7cfdf0cbc3e
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 21797861397
noncomputable def c2564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c3333cccf3c3ff000c3c30fcc3c0c
noncomputable def c2564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf7cf1f0c7f3103c7ff1
noncomputable def c2564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2564tll c2564tlr
noncomputable def c2564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbffd33f7cfd3ff7c32
noncomputable def c2564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c2564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2564trl c2564trr
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564tll_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tll.values = true := by
  decide +kernel
theorem c2564tlr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tlr.values = true := by
  decide +kernel
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2564tll c2564tlr (by decide +kernel) c2564tll_closed c2564tlr_closed
theorem c2564trl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564trl.values = true := by
  decide +kernel
theorem c2564trr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564trr.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2564trl c2564trr (by decide +kernel) c2564trl_closed c2564trr_closed
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 23077861397
noncomputable def c2565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c3330c0cf030f0cf3c03f000c3c30fcc3ff0
noncomputable def c2565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f43f1ffc7c3dfcc40f13f33fccf0c7cf1
noncomputable def c2565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2565tll c2565tlr
noncomputable def c2565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23ff7ffdf0cbcf2
noncomputable def c2565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c2565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2565trl c2565trr
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565tll_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tll.values = true := by
  decide +kernel
theorem c2565tlr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tlr.values = true := by
  decide +kernel
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2565tll c2565tlr (by decide +kernel) c2565tll_closed c2565tlr_closed
theorem c2565trl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trl.values = true := by
  decide +kernel
theorem c2565trr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trr.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2565trl c2565trr (by decide +kernel) c2565trl_closed c2565trr_closed
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 3877861497
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7cf000c3c3033c0cfc
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3230fbffdf3f43fd3ff7032
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 2597861597
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f7cfc00c3c3033f3c31
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc32c3f4cfdf3f4c3e
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 3877861597
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4c3d03c70f1f0f4cfcf3f3c3000c0c3030f3c31
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c0fec3f803ef3f7c3230f80cf
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 8997861597
noncomputable def c2569tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f0fcfc0c7f03c000c0f030fc0c0f0fc
noncomputable def c2569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf7f03d0ccf7f3f1fc3c433f13cfc4f03d
noncomputable def c2569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2569tll c2569tlr
noncomputable def c2569trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c8f0fdfc3f7ff3d03cf43f3d3fcf430fd
noncomputable def c2569trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3cf0cffc0f8f0fefc3fbf0cf
noncomputable def c2569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2569trl c2569trr
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2569t⟩
theorem c2569tll_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tll.values = true := by
  decide +kernel
theorem c2569tlr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tlr.values = true := by
  decide +kernel
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2569tll c2569tlr (by decide +kernel) c2569tll_closed c2569tlr_closed
theorem c2569trl_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569trl.values = true := by
  decide +kernel
theorem c2569trr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569trr.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2569trl c2569trr (by decide +kernel) c2569trl_closed c2569trr_closed
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10277861597
noncomputable def c2570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0ff0ffc3c3c03c0cf000c3c30fcc3cf0
noncomputable def c2570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f43f1ffc7c3dfcc40f13ff3ffcf0c7cf1
noncomputable def c2570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2570tll c2570tlr
noncomputable def c2570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbcf2ffc8c3ef0c83320ff4ffdfff7f32
noncomputable def c2570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c2570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2570trl c2570trr
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570tll_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tll.values = true := by
  decide +kernel
theorem c2570tlr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tlr.values = true := by
  decide +kernel
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2570tll c2570tlr (by decide +kernel) c2570tll_closed c2570tlr_closed
theorem c2570trl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570trl.values = true := by
  decide +kernel
theorem c2570trr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570trr.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2570trl c2570trr (by decide +kernel) c2570trl_closed c2570trr_closed
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 14117861597
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83fff0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 15397861597
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fbcfdf0c83fff0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 16677861597
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe30fbc3e33f8cff
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 21797861597
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f1f0f7cfcfff3c3c00c3c3033f3c31
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30f8cfe3ff7ffdf0c8ffe
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 23077861597
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfcf3f03f000c3c30f0f0ffc
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3fe3ff8c3ef0c83f233fbffe
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 550181297
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3f8c3e30cbc3203f8cfd03c7c3df030030f0c0c0cf0c7cfd
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 1062181297
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c3c0c
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc320ff4ffdfff4c3e
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 5670341217
noncomputable def c2578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d03c70f1f3c7cf0f0c7f3000c3c3033c3f31
noncomputable def c2578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb032f0c83323ff7ffdf3f43fdcff4032
noncomputable def c2578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2578tll c2578tlr
noncomputable def c2578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff3e000c3030cfb33ef3c8c3ef0f8f3e
noncomputable def c2578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf333fccf0c3f30ff30c00fc03c0cf
noncomputable def c2578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2578trl c2578trr
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tll_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tll.values = true := by
  decide +kernel
theorem c2578tlr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tlr.values = true := by
  decide +kernel
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2578tll c2578tlr (by decide +kernel) c2578tll_closed c2578tlr_closed
theorem c2578trl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578trl.values = true := by
  decide +kernel
theorem c2578trr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578trr.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2578trl c2578trr (by decide +kernel) c2578trl_closed c2578trr_closed
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 7718341377
noncomputable def c2579tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc33f3300cc303330000c0f030fc0c0f330
noncomputable def c2579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf7f03d0ccf7f0f1fc0c400f13c3c4f03d
noncomputable def c2579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2579tll c2579tlr
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ffc3e3c33c3c3efc0f80c3e3f0fbf0323f3f7fcfd033f430fd3c3f7f0fd0f3f4303e
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2579t⟩
theorem c2579tll_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tll.values = true := by
  decide +kernel
theorem c2579tlr_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tlr.values = true := by
  decide +kernel
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2579tll c2579tlr (by decide +kernel) c2579tll_closed c2579tlr_closed
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 7718341577
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f031003c4f33c000c0f0300ccf3f33c
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ffcfe3c33c3cfefc0c8303e033f8fcfe
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 8998341217
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7cf1f0f40f100c3c30f0c4cf1
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333fc32fcf4cfdf3f4c3e
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 10278341217
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7cf000c3c3033c3c31
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333cc3e3ff7ffdf0c833e
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 11622341217
noncomputable def c2583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x280039b5002ae85e6d40000003281016600016340004217aa1055a7742f00156edd0bc00000000060005680001800010e842ee0b358000281
noncomputable def c2583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9af3bdef6ea6bc8007dba9af203ef6ea6bc9f7bdba0567b7417766b28000382acd67dbb306b35ef6ecc105667741774002800068e
noncomputable def c2583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2969299774657) c2583tll c2583tlr
noncomputable def c2583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x567bdba0bc0599f6e82f05667dba0bc059ef6e82f0000e841c5c05980ee82f0001083900cb358007717acd6001dc5c15980ee82f
noncomputable def c2583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xacd7bdedd9cb359f7b767acd67dedd9cb35ef7b7670000e841d5cb3580fb767002a774213c002edd084f002bb74213eb3580fb767
noncomputable def c2583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702351439) c2583trl c2583trr
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2879456990) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb7421b740ee86f6e3edc03b80038000), (unpackWindows 7 3 5 0x5415980b3acd659ac0028000), c2583t⟩
theorem c2583tll_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tll.values = true := by
  decide +kernel
theorem c2583tlr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tlr.values = true := by
  decide +kernel
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2969299774657) c2583tll c2583tlr (by decide +kernel) c2583tll_closed c2583tlr_closed
theorem c2583trl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583trl.values = true := by
  decide +kernel
theorem c2583trr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583trr.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702351439) c2583trl c2583trr (by decide +kernel) c2583trl_closed c2583trr_closed
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2879456990) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 11686341217
noncomputable def c2584tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d560000a06db9c20ecc05ee70ebb302db9c3aecc05ee603bb302db980eecc00000000060005680001805ee600006017b9c20ecc0
noncomputable def c2584tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ce8776e7755ba10db9002ce8436e7755ba1ddb9000a000ead77558007db90000000ca0405a800058d5eea00016340043a10db9
noncomputable def c2584tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3802522452609) c2584tlll c2584tllr
noncomputable def c2584tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6eb08397957ba80ee5e5b6ea03b97957bac20e5e505b70766b36abdf5d9acdaaf67766b3416d9dd9acdaaf70766b3416df5d9acd
noncomputable def c2584tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abdc1d0ec2aaf67743b0816d9dd0ec202370743b0aabd800099eb6eb0eb9796ab28000382000a0001a3808d9dd0ec2
noncomputable def c2584tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1630682146277) c2584tlrl c2584tlrr
noncomputable def c2584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2937086556877) c2584tll c2584tlr
noncomputable def c2584trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1083900c16dc1d09f6aaf7d7427d816df5d09f6aaf677427d816d9dd09f60237d743b0aabdf5d0ec205b7d743b0aabdc1d09f6
noncomputable def c2584trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dbac20e82fb6ea03ba0bc05ac20e82f5eeb083a0bc05a80ee82fdd56001dc5c0003a1071700010ebac8d7ba80ee82f
noncomputable def c2584trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778865506071) c2584trll c2584trlr
noncomputable def c2584trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaf7d74215eabdc1d085705b7074215c002f5d0857aaf6774215c16d9dd08575eeb0eba0bedbac3ae82f000a774215c002c1d0857
noncomputable def c2584trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3a1d76f0010e875dbcb55ba1d76fdd56e875dbf755ba1076f0001083ad6c00043aeb5b2d56e841dbc00b3a1076f
noncomputable def c2584trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98236696663) c2584trrl c2584trrr
noncomputable def c2584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24364378159) c2584trl c2584trr
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98182172354) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d0eba10eba10740ee843ae841c03b80038000), (unpackWindows 11 3 5 0xb6eabd8016b6eabdd405aeeab2d5600200028000), c2584t⟩
theorem c2584tlll_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlll.values = true := by
  decide +kernel
theorem c2584tllr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tllr.values = true := by
  decide +kernel
theorem c2584tll_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3802522452609) c2584tlll c2584tllr (by decide +kernel) c2584tlll_closed c2584tllr_closed
theorem c2584tlrl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlrl.values = true := by
  decide +kernel
theorem c2584tlrr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlrr.values = true := by
  decide +kernel
theorem c2584tlr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1630682146277) c2584tlrl c2584tlrr (by decide +kernel) c2584tlrl_closed c2584tlrr_closed
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2937086556877) c2584tll c2584tlr (by decide +kernel) c2584tll_closed c2584tlr_closed
theorem c2584trll_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trll.values = true := by
  decide +kernel
theorem c2584trlr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trlr.values = true := by
  decide +kernel
theorem c2584trl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778865506071) c2584trll c2584trlr (by decide +kernel) c2584trll_closed c2584trlr_closed
theorem c2584trrl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trrl.values = true := by
  decide +kernel
theorem c2584trrr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trrr.values = true := by
  decide +kernel
theorem c2584trr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98236696663) c2584trrl c2584trrr (by decide +kernel) c2584trrl_closed c2584trrr_closed
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24364378159) c2584trl c2584trr (by decide +kernel) c2584trl_closed c2584trr_closed
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98182172354) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 11942341217
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd6e842ee4059c20e5d50166000163400280039b5000b07566d4b3580002810000000ca0400041c8180000000006000568000180015b083aa800003903281
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb974213cb35ba1975f016603ba0bc059c32e82f000a774213c000420e4032cd6001dc5e6bb9dd0cc2000a0001a38002c1c868e9aef97433080003a10717
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659255845762) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d0cba10cba07742197420e01dd07200038000), (unpackWindows 4 3 5 0x16659ac0028000), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659255845762) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
