import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1505M : Machine 4 := unpackMachine4 3877583337
noncomputable def c1505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c003300c3030f3033c0c3000c3030f0c0ff0
noncomputable def c1505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c4fccff30ccc3c33f0cf3300f1
noncomputable def c1505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1505tll c1505tlr
noncomputable def c1505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff23ff7ffd0fcbcfd0ff70fdffc40fd33f73fd
noncomputable def c1505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3fec0fb33ec3f8ffe
noncomputable def c1505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1505trl c1505trr
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tll_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tll.values = true := by
  decide +kernel
theorem c1505tlr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tlr.values = true := by
  decide +kernel
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1505tll c1505tlr (by decide +kernel) c1505tll_closed c1505tlr_closed
theorem c1505trl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trl.values = true := by
  decide +kernel
theorem c1505trr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trr.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1505trl c1505trr (by decide +kernel) c1505trl_closed c1505trr_closed
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 3877583357
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff03030f3000c0c3033c0f0c
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf403dc0f433dcfc4ff133c7cf10fc7ff1
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8ffdfff43f2f3f43fd03f70fd33f73fd
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3fec0fb33ec3f8ffe
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 3877583377
noncomputable def c1507tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333cccf3c0ff000c0c3033c3ff0
noncomputable def c1507tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdcfc4ff103c70f10fc7ff1
noncomputable def c1507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1507tll c1507tlr
noncomputable def c1507trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfb03e0cfb33e3fcbff2fff43f2cfc803e
noncomputable def c1507trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1507trl c1507trr
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tll_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tll.values = true := by
  decide +kernel
theorem c1507tlr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tlr.values = true := by
  decide +kernel
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1507tll c1507tlr (by decide +kernel) c1507tll_closed c1507tlr_closed
theorem c1507trl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trl.values = true := by
  decide +kernel
theorem c1507trr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507trr.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1507trl c1507trr (by decide +kernel) c1507trl_closed c1507trr_closed
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 3877583397
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0c33c03f2300f80ffe003c433f1000c330300cf30c0fd
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 3877583437
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0c3c00c0c30f0c3c3c
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4ff1c3c43f1cfc7ff1
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe0ffb3fe3ff8ccf
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 3877583457
noncomputable def c1510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c31f0f0cfc00c0c3030f3cfc
noncomputable def c1510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f7ff10fc73f13fc7c3d
noncomputable def c1510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1510tll c1510tlr
noncomputable def c1510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff2c0f83f2cff4ffdfff73f2
noncomputable def c1510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffef3f83fecffbffe
noncomputable def c1510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1510trl c1510trr
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510tll_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tll.values = true := by
  decide +kernel
theorem c1510tlr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tlr.values = true := by
  decide +kernel
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1510tll c1510tlr (by decide +kernel) c1510tll_closed c1510tlr_closed
theorem c1510trl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510trl.values = true := by
  decide +kernel
theorem c1510trr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510trr.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1510trl c1510trr (by decide +kernel) c1510trl_closed c1510trr_closed
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 3877583497
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f433f13cfc7f3f13cff3f3fc000c330300cff000f1
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33ffffe0c33cf0cf03ff83ffe00fc8c03ef00f8fffe
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 3877583537
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd03f70fd0ff7ffd
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 3877583557
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4ff10fc73f1ffc40f13ff3ffc33f003030c0c3cf3f30f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fffecff8ffe333f0feffcb03ecfc8ffdfff43f23fc83fe
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 3877583577
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdffc40fdcfc70f10fc4ff1fff3cfc3ff0c3c00c0c3033f00f1
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cffefffbccf0ff80fec3fbff2cfc8ff2c0fb3fe
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3877583597
noncomputable def c1515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c0c3030f3cfc
noncomputable def c1515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcbff10fc73f13fc40fd
noncomputable def c1515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1515tll c1515tlr
noncomputable def c1515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff80feffc803ec0fb0fe
noncomputable def c1515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1515trl c1515trr
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1515t⟩
theorem c1515tll_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tll.values = true := by
  decide +kernel
theorem c1515tlr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tlr.values = true := by
  decide +kernel
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1515tll c1515tlr (by decide +kernel) c1515tll_closed c1515tlr_closed
theorem c1515trl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trl.values = true := by
  decide +kernel
theorem c1515trr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trr.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1515trl c1515trr (by decide +kernel) c1515trl_closed c1515trr_closed
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 3877591217
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2c0f80fdc3f40f100c0c30c3c43f2
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 4005599217
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ffc3333f3c3ffcb03e0f0cfc3
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 4133599217
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c40fd00c0c3003c70fd
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cfc3c0f83c3cf0ffc3
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 4325599217
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d5700039ad01d968da3540000e7689d01d8000e6b595700039ad0000000ca040005a2828100000000600ec58000180ab9600006000005a3689d
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x764ed1aa2655d1b46b68076000058e755c000163807646d1aa2755c39da3540000065382755d68da3540760e768d5655c39da3540004505382
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741435398357) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ced1b33000e01ceccc0038003617000f68a185c003c6d1b33755c01ceb6800046d1403655d3b46b69d574ed1ada655c01ceb680004ed1403
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabaa000dd3eaeada367473b2a39d9d1eaea8e767473b2a01ceceeaea8073b3babab1b46cececaced1b3babab3b46cececada36747
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016505113403) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016292969178) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ced68d8039ced18da368a00018000), (unpackWindows 7 3 5 0x15754ecabaae655c03b00038000), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741435398357) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016505113403) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016292969178) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 4389599217
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf03f0c3fc303cf803f2300f833c303ff400f1303f433f0000c330300ffc00f32
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 4453599217
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf300f833c303c3cc0fd000c33030003c403f2
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 4773599217
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f3ffcb03e0fccff3
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 3880655237
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f2f3c4c0d33340f1c3c700c00c303030c4cf1
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffe03fb0fe3fcbff2c0f83fe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3880655337
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdf3c70f133c4c0d30c400cc030c3000c3030f0c00f1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3ff83fecffbffe03fbff2c0fb3f2f3343f23fcb0fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 3880655357
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343f2f037cf13034ccdc3c7c3103c700c00c303030c4cf1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cffe0ffb3fefffb0fe33fb03e3fcbff203fbcfe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 3880655437
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd3034cf1f3c40cd03c703c30c4c3000c303000f30f1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cffe0ffb3fefffb03e03f8ff20fcb3f2ffcb0fe
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 3880655457
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f2f3c4c0d33340f1c3c703c00c303030c4cf1
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffe03fb0fe3fcbff2c0f83fe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 3880655537
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff0ffc303cf3c03f000c303033c33f0
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf1cff0c3103c7cf1
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cf34fcd3337ccd0f37fcd
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe03fb0fe0ffbffe
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 3880655557
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f2f3c4c0d33340f1c3c703c00c303030c4cf1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffe03fb0fe3fcbff2c0f83fe
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 3944663217
noncomputable def c1530tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c703100c303000c4c31
noncomputable def c1530tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbccdc034c0d3337032
noncomputable def c1530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1530tll c1530tlr
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cc033ffbffe303c3fe03fb0feffc83f2cfc8ff2c0fb3fe
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tll_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tll.values = true := by
  decide +kernel
theorem c1530tlr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tlr.values = true := by
  decide +kernel
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1530tll c1530tlr (by decide +kernel) c1530tll_closed c1530tlr_closed
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 4584663217
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2f334c0d3337032c3c4c3103c403100c3c30c0c700d
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc3f8c33f03fff2c0fb3f2f3c83f23fc80fe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 3944671217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f23034ccdf3370f133c4c3100c303003c7cf1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffe300f0fe0ffb03e3fcbff203fb3fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 4584671217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323034ccdf3340f100c3c3030c70f1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3f8c33333f03ecfc8ff2ffc80fe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 3944679217
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc00cccf03fbff2c0fb0fecfc8c0d0fc80f100c0c31c3c4ff2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 4584679217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd33340f1c3c7c3000c0c3030c4c0d
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cc00fc03c0fec3fbff2cfc8ff2c0fb033
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 4904679217
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff343f20f373cd3f340f1c3c7cf000c0cf030c4c0d
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f033033f0cfc0f80fe3fcbff200fb0fe
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 3880695237
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0fe333f03e3fcbff203f83f2c3c4c0d30c4030003300c03c73f2
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 3880695337
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3103c70f13c33f0cf03030ccc30c31
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c334ccd3034f0d0337ccd
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3ffbffe333c3feccf80fec3fb3fe
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 3880695437
noncomputable def c1539tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf303cf3c0ff0ffc0f30fcc033000c0c30ccc0cf0
noncomputable def c1539tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff130370f133c7cf130c4f31ccf0f3cfcf00f1
noncomputable def c1539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1539tll c1539tlr
noncomputable def c1539trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2ff343f2cfc83cdcf34ccd03370cdf334fcd
noncomputable def c1539trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3feccf80fec3f8ffe
noncomputable def c1539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1539trl c1539trr
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tll_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tll.values = true := by
  decide +kernel
theorem c1539tlr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tlr.values = true := by
  decide +kernel
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1539tll c1539tlr (by decide +kernel) c1539tll_closed c1539tlr_closed
theorem c1539trl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539trl.values = true := by
  decide +kernel
theorem c1539trr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539trr.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1539trl c1539trr (by decide +kernel) c1539trl_closed c1539trr_closed
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 3880695457
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0fe333f03e3fcbff203f83f2c3c4c0d30c403000f303c03c73f2
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 3880695537
noncomputable def c1541tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303cffc003ccfc3cf00fc0ff0c3c3f3003c333000c03303cc0cf0
noncomputable def c1541tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f13cc40f1fff33fc3ff0c31f3f30fc33f3f3cccf0f3c03f03fc
noncomputable def c1541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1541tll c1541tlr
noncomputable def c1541trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdcf34fcdf3370cd33343cd3c37ff130373f1f3c43f13fc40cd
noncomputable def c1541trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffb3fe3ff8ccfc3fb33e03fbff2cfc8ff2c0f83fe
noncomputable def c1541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1541trl c1541trr
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tll_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tll.values = true := by
  decide +kernel
theorem c1541tlr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tlr.values = true := by
  decide +kernel
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1541tll c1541tlr (by decide +kernel) c1541tll_closed c1541tlr_closed
theorem c1541trl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541trl.values = true := by
  decide +kernel
theorem c1541trr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541trr.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1541trl c1541trr (by decide +kernel) c1541trl_closed c1541trr_closed
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 3880695557
noncomputable def c1542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf0f3000c0330ccc3f30
noncomputable def c1542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c40f1fcf0c313cc70f1
noncomputable def c1542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1542tll c1542tlr
noncomputable def c1542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbccd03370cd33343f2
noncomputable def c1542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333f3fe03fb0fe0ff8ffe
noncomputable def c1542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1542trl c1542trr
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542tll_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tll.values = true := by
  decide +kernel
theorem c1542tlr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tlr.values = true := by
  decide +kernel
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1542tll c1542tlr (by decide +kernel) c1542tll_closed c1542tlr_closed
theorem c1542trl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542trl.values = true := by
  decide +kernel
theorem c1542trr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542trr.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1542trl c1542trr (by decide +kernel) c1542trl_closed c1542trr_closed
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 3944703217
noncomputable def c1543tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1d9900000515000000000328100000559562813b2327a9ea7d800000000001803b2320000a7d83b232029ea7d801d8900000281
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xec0000ab650000002acab55000007aacab55000ec029eab550000753d56eb101d910014fdc901d9153d4fdc9000ec7a9eab55
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30066175665) c1543tll c1543tlr
noncomputable def c1543trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7aadda9e000ec0000048e0000002adda9e000000006538201d9553d4f56d00015001565750001553d5657500000b2ac5382
noncomputable def c1543trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1d9153d5692b000075595661701d910015692b000ec7aaca8da000ec029fbac6000ec7a9fbac6000ec02aca8da0000700003617
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1013612305574) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32525788706157) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x5595653d560015653d4f0014f7aaca02aca7a9ea029ea0000a0000300000), (unpackWindows 4 4 5 0x1d91000ec0000700000), c1543t⟩
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543tll.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543tlr.values = true := by
  decide +kernel
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30066175665) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543trl.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543trr.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1013612305574) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 3) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32525788706157) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 4584703217
noncomputable def c1544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x61582813b36000145400000032816466ac29f80ec4800028100014560a05919f1fc7d064660029f81919807c7d00000000060191980001806466a7f1f41919f28a7e0
noncomputable def c1544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b22fe3f934000728ac5d3b23453f934ec8e14fe4d3b223e3f93407671fca453b22000f934076007ca45000efe53ec40038158fb101d8a7f2914ec8814fe4d
noncomputable def c1544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955862961) c1544tll c1544tlr
noncomputable def c1544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac7ee780760005da60000ac14e08076000048e0001ca7ee7800bd15857d002f85615f400bbf9457d01d8002b1b400b8f9457d002e05615f40000065382
noncomputable def c1544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b2345626acec8e1589ab3b223e526acec8bf949ab3b2205626ac003d158617000f856185c003800361701d9ca2a3880762b0a8e2000e056185cec880009ab
noncomputable def c1544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675427042) c1544trl c1544trr
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45132893) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x38fe29fc00f985628ac01587f283e51fc78f8fc29f453c0a7ab0ae51400280018000), (unpackWindows 4 3 5 0x3b2203b00038000), c1544t⟩
theorem c1544tll_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tll.values = true := by
  decide +kernel
theorem c1544tlr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tlr.values = true := by
  decide +kernel
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955862961) c1544tll c1544tlr (by decide +kernel) c1544tll_closed c1544tlr_closed
theorem c1544trl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trl.values = true := by
  decide +kernel
theorem c1544trr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trr.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675427042) c1544trl c1544trr (by decide +kernel) c1544trl_closed c1544trr_closed
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45132893) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 3880711217
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc3f8ccfc0fbff200f80fecfc8c0d0fc80f100c0c31c3c4ff2
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 3944719217
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c40f100c303030c70f1
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f2f334032c0cb0f2
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefff83fec0f80fec3fb3fe
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30fc03cc0f0c3cf0f
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 4584719217
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c8032c0cb0f233370f13034c3100c3c3003c7ccd
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3c30fcc3ff0fc03cc33003c0feffcb03ec3f8c0f
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 3880735237
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd33c7cf130f4c3103c7c3000c3030f0330f1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcff8ffefff80fec3fbff2cfc8ff2c0f83fe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 3880735337
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdf3c4c3dc3c4c3103c4cf1303000cc030c3000c3030f0c3c0c
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccfcffb0fe0ff8ffec0f8ff2ffc83f233f7cfdcfc80fe
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 3880735357
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f4c3100c3c30f0300f1
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03fb0fe333fff20fcb3f23fcb03e
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 3880735377
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f230f7c3d33f7c3103c7c0c00c3c3030c70f1
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f0fe33fbcfe30fbc3e3fcbff2c0f80fe
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 3880735437
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c30f0f00f1
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333f03ecfc8ff2ffc80fe
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 3880735457
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f130f7c3d30c7c3100c3c30f0f00f1
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccfc0f80fecfc8ff2ffcb0fe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 3880735537
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3c33f3cfccfc0ff000c3c300fc3ff0
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff103c70f13ff3ffc30c43f1
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1554tll c1554tlr
noncomputable def c1554trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fcbff23ff7ffdf3f43fdcff43f2
noncomputable def c1554trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1554trl c1554trr
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554trl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554trl.values = true := by
  decide +kernel
theorem c1554trr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554trr.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1554trl c1554trr (by decide +kernel) c1554trl_closed c1554trr_closed
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 3880735557
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c30f0f00f1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333f03ecfc8ff2ffc80fe
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 3880735577
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30c40f100c3c30f0f30f1
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccfef3f8ccfc0f80fecfc8ff2ffcb0fe
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 3880735597
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c4c3d33f4c3100c3c30f0f00f1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333f03ecfc8ff2ffc80fe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 3880743217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f230f7c3d0fc80f100c0c31f0c70f1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333f0feffcb03e03f8cfe
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 3944751217
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f0c83f233f4c3df0f7cfd33c40f1c3c4c3100c3030f0c7cf1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc03f3fb0fe33fbc3effcb03e03f83fe
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 4584751217
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2f0f4cfdf3f40f1c3c4c3100c3c30f0c4c3d
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfef3fbc33f0f80fe3fcbff2c0fb0fe
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 3944759217
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcfd30f4cfdc0cb0f133c4c3100c303003c7cf1
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8c03f03c3fecff80feffcb03ec3f8ffe
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 4584759217
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f703203c70f100c3c3030c4c3d
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf03fb0fe3fcbff2c0f8c33
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 3880775237
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c70cc00c000c0330c31
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333f03ecfc8ff2ffc80fe
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 3880775257
noncomputable def c1564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf33ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ff1ffc403dc3c43f1ff30c3103c73f1
noncomputable def c1564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1564tll c1564tlr
noncomputable def c1564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbffd0fcb3f20ff73fdc3f4cfdf3f4ffd
noncomputable def c1564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe03fb0fe0ffbffe
noncomputable def c1564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1564trl c1564trr
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564tll_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tll.values = true := by
  decide +kernel
theorem c1564tlr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tlr.values = true := by
  decide +kernel
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1564tll c1564tlr (by decide +kernel) c1564tll_closed c1564tlr_closed
theorem c1564trl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564trl.values = true := by
  decide +kernel
theorem c1564trr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564trr.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1564trl c1564trr (by decide +kernel) c1564trl_closed c1564trr_closed
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 3880775277
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f130f4c3100c00ccc3300f1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333f03e3fcbff200f80fe
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 3880775337
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0c003300c3fc03f0cfc3ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf103c70f130c4fccff30f310f300ccc330f0c0c3330cfc333cc
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23ff7ffd0ff4cfdf3f73fd03f4c3d3cf4ff10fc73f1ffc70fd
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cffefffbccf0ff80fec3fb03e3fcbff2ccfb3fe
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 3880775437
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc30c73fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0feffcb03ec3f83f2cfc8cfdc3c4c3df3f4ff2
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 3880775457
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0fe333f03e3fcbff203f83f2c3c4c3d30c403003f30fc03c73f2
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 3880775477
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43f203c70f130f7cfc30c70fc00c00fc33f3c31
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f0fe33fbcfe30fbc3e3fcbff2c0f80fe
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 3880775537
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3fc7ff130f43f130c40f1c3c73f1
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1570tll c1570tlr
noncomputable def c1570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1570trl c1570trr
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570trl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570trl.values = true := by
  decide +kernel
theorem c1570trr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570trr.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1570trl c1570trr (by decide +kernel) c1570trl_closed c1570trr_closed
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 3880775557
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3fc7ff130f43f130c40f1c3c73f1
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcbffd0ff73fd3ff43f2
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 3880775577
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0fe333f03e3fcbff203f83f2c3c4c3d30c403003f30fc03c73f2
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 3880783217
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f7ff1cfc4ff1c3c403030c40f10fc4c3d
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffffb3fe3ff8ccfc3fb03e03f8ff20fcb3f2ffc83fe
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 3880791217
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03fbff2c0fb0fecfc8c3d0fc80f100c0c31c3c4ff2
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 3880799217
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c0c3103c4c3d
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f0fe00fb03e03f80cf
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 3947847217
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c4cf100c303003c7cf1
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc03f3f83fec0fbc3e33fb3fe
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 4011847217
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8cf2f3cb0f100c303103c7032
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc033fcbff2c0fbc03
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 4267847597
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc8c320fc80f100c0c3cf0f30f1
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc03ffc803ec0f80cf
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 4587863217
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3203c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33303cccfffcb03e0fcb3f23fc8c33
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 4587871217
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccfffcb3f23fcb03e30c8ccdf3340f100c3c30c3c43f2
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 4587879217
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f33403230cb0f100c3c3003c4ccd
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cc333fcbff2c0fbc33
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 4587911217
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f230c8cf2f3c8ccdf3340f100c3c30c3c7032
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0cfc0fccf8f3effcb03e0cfbf3e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 4587919217
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f230c80f2c3c8ccdf3340f100c3c30c3c7032
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f30f3c3ff0ff0ccc0fffcb03e30cc30f
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 4587943217
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203c70f100c3c30f0c7c3d
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcfef0ccccfc0fbc3ecfc8ff2ffc8cfe
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 4587951217
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0f100c3c3003c4cfd
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f03ecfc8ff2ffcbc3e
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 4587959217
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3f703230cb0f100c3c3003c4cfd
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cc333fcbff2c0fbc33
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 4587983217
noncomputable def c1587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c3c3003c43f1
noncomputable def c1587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c8ffdf3f43fdcff7ffd
noncomputable def c1587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1587tll c1587tlr
noncomputable def c1587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fb0fe33f8c3e3fcbff2c0fbc3e
noncomputable def c1587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc33cff8ffefff8ccf
noncomputable def c1587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1587trl c1587trr
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tll_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tll.values = true := by
  decide +kernel
theorem c1587tlr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tlr.values = true := by
  decide +kernel
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1587tll c1587tlr (by decide +kernel) c1587tll_closed c1587tlr_closed
theorem c1587trl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trl.values = true := by
  decide +kernel
theorem c1587trr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trr.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1587trl c1587trr (by decide +kernel) c1587trl_closed c1587trr_closed
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 4587991217
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c4cfd00c3c3003c7cfd
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc33f3f83fec0fbc3e33fb3fe
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 4587999217
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8c32f0c83f2c3c4cfd00c3c3003c7cfd
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cfc3fbc33c0f8c3e03f8ccf
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 4651847217
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c3103c4c32
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccfeffcb03ef0fbcfe
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 4907847597
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbc320fcb3f203c70f100c0cfcf3f0c32
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0ccccf30f80fec3fbccf
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 3951047217
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c43f2cfcb0f100c303003c4cf1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cffec0f83fecffbffe
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 4015047217
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f03e3fcbff2300c3f233cbcf2c3c4030c0c40f1c0cb3f2
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 4271047297
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c0300f100c303000330f1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003300cccfcff8ffeffcb03e0ffbffe
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 4271047357
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203cb0f1c0cb0f2f0c703130c700c00c000c00c40f1
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ff3f8c03f03c0fec3fbff2cfc8ff2c0f8cfe
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 4271047397
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c00030c00f3003003c403f2000c0000c30030c03e
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 4271047557
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233c7cf10fc80f100c003cc0f30f1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3feffcb03e0ff8ffe
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 4271047597
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e003c40cf100fc8033c000c00330300f0c33c
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f3cc30c33c0cc3cc00c30c3cc30c3cc3
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 4335095217
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c00d33034c30d00cc000f1000c030300f0c00cf1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f30c3cf30c30cfcc00f3c03300f8cc3e30cfb3303
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 4335175217
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff4c03230ff4c03d00ff40ffd003c43ff0cffc330f0000c030f003fc00ff1
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0c33f30cfccf3ccffecc00cc0fe03fc8c03e30ffb300f
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 2) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 4591063217
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb03e
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 4591071217
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc0f8ff2ffc8c330fc8ccdf3340f100c3c30c3c73f2
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 4591079217
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333f03e3fcbff230cc3f2f334032c3c4030f0c00f133373f2
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 4591119217
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb03203cb0f2c3c4ccd00c3c3003c7ccd
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccf303c30fffcb03e30cf30f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 4591143217
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f703203c70f100c3c30f0c7c3d
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333ccfe3fcbff2c0fbcfe
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 4591151217
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fc3effcb03e30cf3f2f3f43f2c3c4030f0c00f133f4ff2
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 4591159217
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f03e3fcbff230cc3f2f3f7032c3c4030f0c00f133f73f2
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 4591183217
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf303fffe30ccccfcffb0fe0ffbff2cfc8ff2c0f8ffe
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 4591191217
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3f43f2cfcb0f100c3c3003c4cfd
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cffec0f83fecffbffe
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 4591199217
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0320fcb3f2c3c4cfd00c3c3003c7cfd
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf303cccf03fb0fe30cfccf
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 4655047217
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcfec0f8cfe30ccff20fcb3f2c3c4030f0c40f1c0cbff2
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 4911047357
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f310f333cc00c00ccc330331
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f2c0cb33203c8cf2
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1612tll c1612tlr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f3fb3fe30cf0fec0fb33e03f8cfe
noncomputable def c1612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f3fccc0ff03ff0f
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trl.values = true := by
  decide +kernel
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trr.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 4911047397
noncomputable def c1613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032303c8cfcc003c403f103330cccc000c00cf030330c3cc
noncomputable def c1613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8cf3e303f8ccfe33fc8c03e00fc8c3f203fc8c33e
noncomputable def c1613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1613tll c1613tlr
noncomputable def c1613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf30f3cf3cf33f3ccccc3f33cc0cc03330cccf3f33
noncomputable def c1613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc33c3ccfccc3f3f0f0c33f3ccf
noncomputable def c1613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1613trl c1613trr
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1613t⟩
theorem c1613tll_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tll.values = true := by
  decide +kernel
theorem c1613tlr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tlr.values = true := by
  decide +kernel
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1613tll c1613tlr (by decide +kernel) c1613tll_closed c1613tlr_closed
theorem c1613trl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trl.values = true := by
  decide +kernel
theorem c1613trr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trr.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1613trl c1613trr (by decide +kernel) c1613trl_closed c1613trr_closed
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 4911047557
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0323fc7ff10fcb0f10fc70fc00c00fc03c73f1
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303cccff33cffefff83fec0fb0fecff8c33
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 4911047597
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fe30ff80ff2300c803f2300f8cffc003c4c0fc000c00ff003ff00ff1
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0c33f30cfccf3c3ff3cffcf33f3cc0cc33f303fcf300f
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 4975095217
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f34c0cd03334c3cd0fcc000f1000c003300ccc00cf1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f33f3cffcc30cfcc0cf30f3300f8c33e33cfb3cf3
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 4975175217
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03200fc80ffd03fc4c0fd33ff43ff0cffc333f0000c033f003fc000f1
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3f3033cc03cc3fe300f8c0fe33ff830cf
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 3893455237
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0f343f2c0f80cc00c0cf000300f1
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 3893455257
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0f343f2c0f80f100c0cf0033000d
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
