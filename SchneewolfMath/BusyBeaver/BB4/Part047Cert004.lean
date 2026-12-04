import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c403M : Machine 4 := unpackMachine4 237260567
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03e00f703dc00b03e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 237900567
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f700200f80310000c0030300f1
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 238060567
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30313c333f0cc000c4300c0000030003c00030cc
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f7f3f1000f733f1003c403f10cfc4f3f1
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8c03ef00f8c002003f4c0fdf03f4003e
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30c30c33c30c3003cccf8f33efccfb3003
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 238700567
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300c03e00f703dc0cb03e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 238860567
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f0ccfc330300c0000030003c00030cc
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f7f3f1000f733f1003c403f10cfc4f3f1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8c03ef00f8c032003f4c0fdf03f4003e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30c30c33c30c3003cccf8f33efccfb3003
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 239500567
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c4cc00000c003c00fc0
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c03e300f0f20cf7032cccb3f2
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 877260567
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cc03e00f703df00b03e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 877900567
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f7c0200f80310000c0030300f1
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 879500567
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f100f4ccc0000c003033ccc
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1069420567
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc03d0c080c203300310000c0030300f1
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 827180567
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c0000c003c00f0c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc3e3cf80fe03083c233c4ff100f403e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1339980567
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc00c4c0cc303cc03c333003c00c000003000f003f00
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c803e0cf8c3d3cf43f13cc40f100f40fd
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 126860567
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330031303030c3c33f00f303c000000c003c0000c
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030c0fd00c803e00f4c3d3cc40f10fc4f3d
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 127180567
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30ccc3033cc0003030cfc033003c00c000003000f0030c0
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c0c30cf803200f8c033cf403d30f40f130c4f310fc40fd
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 2236940567
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccc00c4c0cc303cc03c333003c00c000003000f003f00
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f00f833e03ccc3d3cf43f13cc40f100f40fd
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 2573100667
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280068bc2c6e0000c2371b80003088cb6000a2f371500001000000000040254480001002c5400004000028000308
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ca800012640000006795000067b5e5400000cf2812c7267b62f331c99ed8bc00000008a040003daf281
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698276028) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5880067dd8e62f6bf324b19004fdd1cc64013f74632d80cf6c50162000aea65b88002ba9000a033db14058bdafcc9
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc64001a8fe39880cf9362c64001a8fc058800051a2c6467b5fb731919ed7ed96e2000142805880cf936
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2592147007453) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416455985061) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xcf33da00180010000), (unpackWindows 11 3 5 0x1196f31c96398ca998c8b194b718e6202c40028000), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698276028) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2592147007453) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416455985061) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 3853100667
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280067b42bea0000c232fa800030884aa0000c22124000010000000000400af40000100cbd000004000028000308
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x578002aa10000d5b4a040000006695000066ada540000002281000a66aded0afb99ab7b4bbee66aded000000cd281
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133659248564) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x219780066d52be00337326ef800cdcc9015e0019b54057b56dbc17c24000aa8400280cd5bd7c3203356f5f77b56dbc1
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ef80006937015e03360b9f7780cd82e2be0001a4de197800041a2be066adb96ef819ab6e5015e0001069f09000041a
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132719724245) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308410714785) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x19a66ac0030000), (unpackWindows 11 3 5 0xf866efb95f77c2577c0af8432f7dde02bc0028000), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133659248564) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132719724245) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308410714785) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 8973100667
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c433fc000c7f00000003c0000c000303c
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cf0023c33830fd03fc4003d3c0f403fd
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 10253100667
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c433fc000c7f00000003c0000c000303c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cf0023c33830fd03fc4003d3c0f403fd
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 21773100667
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f9badabcccbe6e66af330afbadabcccbe6e001b330002adab7b42bee001b330afb99abccc000a0019ed0afa8000308be6a0000c22f94000010000000000400af40000100000a0000c2000299ab7b4
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcdf2034ef04057b573bc1015e034ef0400280cd5bd000ad5b56f5f7c80d3bc17df2000aa840002dab695015e000aa84000000669500000334a04000356d281000066ada5737c8002aa1
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2beed5b5796f9bb56d5e52bee0335795f7cadab6ddcdf2b6adb76f9b80cd5e5cdf266adb7405799ab6dd7df266adb75f7c80066d5cdf2d5cef0405780066d5cdf20019b54057adab6dd
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2be0b6ae6def982dab9b72be066ae6dcaf800069b7be60001a6def9819ab9b77df2d5b60bb37c80cd82e015ed5b60b805780cd82e7df2000106b37c800041a7df203360bb37cb56d82e
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488103450) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163780041665) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab680cd5b5666ac0030000), (unpackWindows 7 3 5 0x19be5f7cdf372bee02bc0028000), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488103450) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163780041665) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 2605100667
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d7afdb63300000002281000afdb62f000280068bc000a67b62f235e99ed8ccec720000c2000280003082c720000c20b15000010000000000402b648000100ec54000040235e80028bc
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d7a033db14002b5fb6c58d6cfdb66f6bd88002ca98d6c67b66f400280cf6c58d6c0009e940003f6d7958d6c000126400000067950000f6bca040006daf281000067b5e540588002ca9
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 848513) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2c6a67b5fd7b1a99ed7f501620019f94b1aedb3ed9ec6bb6cfb66bd880067e52c6af6cfb64b1a804fed9ec6a013fb64058edafdd50162f6bf756bd8bdafdd5af63b6bf757b1abdb3ed9
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1aedafb6fec6bb6bedbcb1abdafb6f2c6a001acffb1a8006b3fec6af6bedbebd880cfab60162d7eead8058800051aec6afdb5fd6bd8800050a0162033eadabd8b5fbab6
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763094292469) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430605440709) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35fbdb5ef6bc067bf6d33da00180010000), (unpackWindows 8 3 5 0x8d7b1adbb1a9635af6202c40028000), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 848513) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763094292469) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430605440709) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 9005100667
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c433fc000c7f00000003c0000c000303c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03cf0023c3f830fd03fc4003d3c0f403fd
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 14125100667
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c679badf9000000022817c660019f9000299ab7b4000b9baded1f1999ab7e47c660000c60afa80003089bea0000c226f4000010000000000400af40000100000a0000c2000280067b4
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c66bcdd6f405780d9bc57c666cdd6f5f1980cd5bd000a6cdd6f4002af375bd8cde000aa8400066eb695015e000aa8400000066950000d5b4a040005d6d281000066ada5400280cd5bd
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 840321) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15e000106a337800041a015e0019b54af8e6ebccd9be39baf33633780066d52be266af334af88006ccd9be2001b334057dd79bc5015ed5e6f16337b579bc58cdf75e6f166f899abccd
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf8dd799df9be375e677caf8b5799df2be2036677e6f880d99df9be2d5e677e337af378ae2be2001a6de3379b378ae8cde03362b80579b378ae015ebcde2ba6f880069b7
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488944302) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420080745413) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2ebcb57901b2bcdcd9b80cdcdd666ac0030000), (unpackWindows 7 3 5 0xf8ce6f895f18cde02bc0028000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 840321) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488944302) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420080745413) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 15405100667
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc433fc0fff3f00000003c0000c000303c
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f7f03d0c3f4003dfc0c400f103fc4f03d
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c426tll c426tlr
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff0fffcffcfffe3c3f8f3fefc0fffffd0fff4fffdfcff403fd0cff4f3fd03ff4f002
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 16685100667
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x356d281000175b4a040000002281000a66aded0002e6eb7b400000334a04afa80003088cea0000c22334000010000000000400af40000100000a0000c2000280067b4
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57e6f9bc57c679be6f15f1999b9bc5000b7cdd6f405799b9bc59c6666e6f167198002aa1000a03356f40578002aa1000066ada5400066eb6957c66000aa84002b7375bd
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26261) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2719800041a015e03362b8057800041a7c660019b5671980066d57c660001068af8df37ccd8ce37cdf334af8b737ccd2be2033733633880cdccd8ce2dcdf33405780066d5
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf8e6f99df8ce39be677caf899b99df2be2001a6de33880069b78ce266e677e719b7378e67c677cde39a71980cd8e6015f7cde2b9f1980cd8e67c66dcde39a719df378e6
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23546001582) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687012674501) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66f933737cddb9b80cdcdd666ac0030000), (unpackWindows 7 3 5 0x138cdf19c6712be202bc0028000), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26261) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23546001582) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687012674501) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 21805100667
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f430fd03fc4f031003c4003d0fff0303c0cff0300000003c000fc0000031
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcffffffffc0fcf3fe3fffbf0ff3c0083ffd3fff4f3fd00ff433fd03ff4f0fe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 23085100667
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c433fc000c7f00000003c0000c000303c
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fcf0023c3f830fd03fc4003d3c0f403fd
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 460667
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303df00bcf1c3c4cf100f4031c0c4c3c0000c00f0f00f1
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 64780667
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00b00300f4cf1f3c703d03c4031c0c4c3c0000c00f0f30f1
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 128780667
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00b00300f4cf1f3c703d03c4031c0c4c3c0000c00f0f30f1
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 387980667
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcce3f3bfce303bc0efff4c02f008cce
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 391180667
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1c0c40f1c3c7cf1
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d00f703d30f40fd
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcceff3bc02cff4ffdfff7c0e
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 394380667
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f3f0ffcfff0c3cf0f0c000003000f000cfc
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1f0c40f1c3c43f1
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c3cecf3bfce033b0ce003b00ef03bcce
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 397580667
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc003003f4003d0c0f4f002003c430fc000c4f0000000030000c0f003f1
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 403980667
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc003003f4003d0c0f4f002003c430fc000c4f0000000030000c0f003f1
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 407180667
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bc003003f4003d0c0f4f002003c430fc000c4f0000000030000c0f003f1
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 410380667
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d000c400f100fc4303c0000030003c00030fc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf00e0000c000e003f400023c008300e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 419980667
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f00bc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 423180667
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fc02f0fbcfe0ff4ffd03f4cfdf3f7ffd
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
noncomputable def c442M : Machine 4 := unpackMachine4 426380667
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403103c43f130f0cfc0000c00f000ffc
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fc02f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 435980667
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403dfff003103c4cfcf3f3c000000c0030f0ffc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f00bc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 439180667
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403103c43f130f0cfc0000c00f000ffc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00fc02f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 451980667
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcce3f3bfce303bc0efff4c02f008cce
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 455180667
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1c0c4c31f0c70f1
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcceff3bc02cff4ffdfff7c0e
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 458380667
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1f0c40f1c3c43f1
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c3cecf3bfce033b0ce003b00ef03bcce
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 471180667
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c0c3f3f0c0ff300303c0f003fc00000003000fc003f300
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f403f103fc4003d3f0c4f3310cff000313c0c400f1
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0023f0080cfd0f3f403fd3ccf400fd0f0f4fc3d0ccf430fd
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330fcc03f0c0fc0c33c338fcce3c038fc0e3cc3bc003
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 474380667
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cfcc03f0c0ff3003c00000003000fc003fc00
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d003c40ff1000f4fc310cff000313c0c4f331
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0e3c008fc023cc0803fd3ccf430fd0f3f40002
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f300fc303f030fc0033c338fcce0000c0c03
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 483980667
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f130c7ffc00c7c31f3f3c3c33f3c000000c0030f0ffc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00fc3efff7c02f3fbcfd0ff40fd30f7c3d33f4ffd
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 487180667
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403d30c7c3103c4cfc3ff3c000000c0030f0031
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f00bc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 490380667
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403d30c7c3103c4cfc3ff3c000000c0030f0031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f00bc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 499980667
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4c31fff0031f0c4cfcf3f3c000000c0030f0ffc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00fc3efff7c02f3fbcfd0ff40fd30f7c3d33f4ffd
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 503180667
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc403d30c7c3103c4cfc3ff3c000000c0030f0031
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb003f00bc3ef3f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 3136780667
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0f00310000c0030f3031
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cc03c0f7c02c00fc03
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 8256780667
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc03f00b003f00c03d00c40f130f0000300003cf0f0c02
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 9536780667
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf002f000cf003000c400f10000030000c0f0003d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 704780667
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00b03300f4cf1f3c703d03c4031c0c4c3c0000c00f0f30f1
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 771980667
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff3c3cc3f0cfcf00303c00030003000c3c
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31fff0031c0c40f1
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce303bc0efff4c02f008cce
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 775180667
noncomputable def c460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c460tll c460tlr
noncomputable def c460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcceff3bc02cff4ffdfff7c0e
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tll.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tlr.values = true := by
  decide +kernel
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trl.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460trr.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 778380667
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7cfc3ff3ffc30f3c3c0000c00f000cfc
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008ffdfff4002f3f43fd03f70fd33f73fd
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ceff38033c33bccec03bc0e03383ce
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 781580667
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc40031cc0c400f10c0f030fc0000030003c003f0fc
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccf0023c03bf00ecc0f400fdfcfc4003d0c0f7c0fd
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 787980667
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c400f10c3f3f0fc000c7303c3c0f0f0000000030000c0f3f03c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03bc0333c00bf0023c03b303d003f4003d3cfc7f3f10c0f7c0fd
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 791180667
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb1a804f8dc000a29362f0002be4d8bc000b29362f000280088bc000000004014728000100000a0001020002b5ed8bc
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf935e5400000087950000d7b5e5400049af28100000008a04000010f2810000f6bca062a38002795
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2380351406721) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x588a4d7d5000a2949b14002be526c5000b2949b14b1a80526c52c54013ee7405889f7aa9000b26bdb14002b5f26c5
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c540000e0c058ca529368d62000a4f80588a52936016326be4d805880529360162d7ca4d8058be52936
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756539170) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77911957) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x25293e5214a4d7c802949af009f2935f268a4d6bda00200010000), (unpackWindows 6 3 5 0xb1a80b12c55151c0028000), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2380351406721) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756539170) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77911957) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 794380667
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc4003d00fc73031003c4f3f1000c430fcfc3f0f0000000030000c0f03031
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0333c038300ecc03bf00e00038f002fc00bc0fdcc0f400fd0000bc00e
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 803980667
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc02cff4ffdfff7c3e
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 807180667
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1c0c4c31f0c70f1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc02cff4ffdfff7c3e
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 810380667
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc02cff4ffdfff7c3e
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 819980667
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc02cff4ffdfff7c3e
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 823180667
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c0000c00f003c3c
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcfefffbc02cff4ffdfff7c3e
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1031180667
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a65400027119950000054ca0775da711acc00000008a040006233281000a9c46b3005a8009c38000a002ab32cde8009c18000000004000028000508ad9a0003a90b5da711acc
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bd300004832d5c000120c05a8138b46b37a0000c0805a800072aaeea04e2d18b5b00096e1dd6c0025b8405ae233dd9dd6c9c466d400281388d5aeeb88cf766b6681388f5
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780382837173) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1384e2200280048000), (unpackWindows 10 3 5 0x2cdeeebb2d77bad8b5b5775016b5b340028000), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780382837173) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1037580667
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4003d0f3f00031003c4ffc00c0f0f0c00000030003cf0030fc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf33c038f30e0fcf40cfd3c008ff0e
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1043980667
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f1000f400310c3f03cfc003c4ffc00c0f0f0c00000030003cf003c3c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f3f3fcfc0f33fc3bc033f33ccff023c038f0020fcf40cfd3cc08f30e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 1047180667
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c3cf00ffc00c0f0f0c00000030000f000fcc0
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf4303d0f0f403f10f3f00031003c4003d
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30e3fc08f00e3f038fc02003f40cfd3c008f302
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfccf3f0fcfcf33f00cfcc33f0ccfc0f3
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1063180667
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04002a751acc000b3ec6b30002dfb1accae5a0003e9005a8009d38000000004000028000508cb7e0027460002800aacc
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c67d8d500017ec6654b5ca7519b5000a04ea35400027519950001a8cca0400076332810000002a6540004fb1995
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1389185) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5ccef7bf52d720025ba4b5cea33bf52d7319defd405acef7ee5000b7bf635405aea33ee5016b19dfb9405adef7ee5
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb570000483016b3bf731805adefdcc66fcc000120c05a813acc6ae5a04ea3f72df8000302016a0001ca805ac67dcc6
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780844104693) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753916117) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7ecefd8cfa04eaf7bcef78cefa8cefd8cfb14ea200280048000), (unpackWindows 6 3 5 0x32df96b9016b5cb40028000), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1389185) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780844104693) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753916117) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1075980667
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ccf03e3ccf80cfd000f4333d3c00800f10f3f000310c0f000000c000f0c00c3f003f1
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1079180667
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4333d00fc40031003c40ff10cff030fc0f3f0f0c00000030000c0f03ffc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffbc0333f3f8f33e3c3f8f3fe3c0080ffd0fff403fd033f43cfd0cff4f03e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 2432780667
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcc2c0cfc02f3c403dc0f4cc2
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 3712780667
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcc2c0cfc02f3c403dc0f4cc2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15232780667
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c3c0000c0030f0031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc2c0cfc02f3c403dc0f4cc2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
