import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c404M : Machine 4 := unpackMachine4 12711513217
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c1cf30433c10330430c1cc3043cc1cc0040f300c0073030000c0303000cc000c1
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff73ffd0cff730fdcf3f733fd003f43f3dcfcf4333dcff07303dcccf4c0fd
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff8cffe333f8c0fe033f8c3fe03cf8033e30cf8003e033080fc2300f8cf3e
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf3333cc0cf0333cc3cf0cfcf3f3300fcc0f330cccf33330fccf33f3
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 16551513217
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f733fd0ff07303d003f400c1033040f30000c030300c00433c1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe00fccc0ff03cf8c0fe300080fc2000f8c3fe
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 17831513217
noncomputable def c406tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00103cc030013c004f030000c03030cc0c3f030
noncomputable def c406tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f7f03d003f7303d0330433c10ff04f03d
noncomputable def c406tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c406tlll c406tllr
noncomputable def c406tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd3cff7f3fd0fff433fdcc3f4f0fdfc3f733fd
noncomputable def c406tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fb303e3c0f80fc2ffff4c002f0008003e
noncomputable def c406tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c406tlrl c406tlrr
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c406tll c406tlr
noncomputable def c406trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fe30ff833feccff8f0fe303f830fecc3fbf0fe
noncomputable def c406trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcffffe00fcf3ffe03ff8cffe0fff8fffe
noncomputable def c406trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c406trll c406trlr
noncomputable def c406trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc03ff30ffcf0ff303fc30ffcc3fff0ff
noncomputable def c406trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffccfff3cffff3ff03ffc3fff
noncomputable def c406trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209919) c406trrl c406trrr
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c406t⟩
theorem c406tlll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlll.values = true := by
  decide +kernel
theorem c406tllr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tllr.values = true := by
  decide +kernel
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c406tlll c406tllr (by decide +kernel) c406tlll_closed c406tllr_closed
theorem c406tlrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrl.values = true := by
  decide +kernel
theorem c406tlrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlrr.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c406tlrl c406tlrr (by decide +kernel) c406tlrl_closed c406tlrr_closed
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trll.values = true := by
  decide +kernel
theorem c406trlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trlr.values = true := by
  decide +kernel
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c406trll c406trlr (by decide +kernel) c406trll_closed c406trlr_closed
theorem c406trrl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrl.values = true := by
  decide +kernel
theorem c406trrr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trrr.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209919) c406trrl c406trrr (by decide +kernel) c406trrl_closed c406trrr_closed
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 19111513217
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d003f7303d0cf043fc13c0f43001003073030000c0303003cc00cc1
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fe3c3f8c0fe000f80f3e0c3fb3ffd3000b33fdcc3f433fd0fff40fc2
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff0c3fcf03fccfcf303ffc0fff03300fcccffe30ff80ffe3c0cc33f3
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff03ffccfffcffff33ff3cffcc3ff3c3fff0ff0cffff3ff
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 21671513217
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f733fdcc0f433c10ff0400fd003043ff00c0040f30000c030300cfc00cc1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0ff333ff803f3303fc0f3e303f80fc2cfff4c002000f8c3fe
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 22951513217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f733fd0ff07303d003f400c1033040f30000c030300c00433c1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe00fccc0ff03cf8c0fe300080fc2000f8c3fe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 25511513217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffdccff43ffdcc3f7303d003f433fd0cf0400c1033040f30000c030300c0043fc1
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff0ffcc33f303fccc0ff33ff8c3fe03ff80f3e03f08003e303f803f3
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1255513217
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf00200f80c100c0c3030040fd
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 423841237
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e300403000300c1
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 423841257
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f00200f800330040c100c000c0004002
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 423841277
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c00803e000c0c100c000c3004002
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 423841297
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e000c0c100c000c3007002
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 423841337
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e300403000300c1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 423841357
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f00200f800330040c100c000c0004002
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 423841377
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c00803e000c0c100c000c3004002
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 423841397
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e000c0c100c000c3007002
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 423905437
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd0f004330100304003c030f03c30000c030300ccc03001
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c030cc0c0c3e0c00c0c0330308ccc233008030230c08003e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 423913437
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33040cd3c040c1c30403cc0f0c3000c30303cc0c01
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f33e300c30300fb03ec00b302c30833e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 423985437
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400fd0c0043c010fc043f30000f00c30000c030300f0c00c3c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c0c3e0c00c3c0300f08c3c230008cc0233c08003e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 423841457
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e300403000f00c1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1703841477
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e300c0c100c003c3007002
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 2983841477
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f300803e000c0c1000800100c003c3007002
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 4263841477
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc0200f8003030400200c003c3007002
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 5543841477
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000cc03030700200c003c3004c02
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 8103841477
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e300c0c100c003c3007002
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 9383841477
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f300803e000c0c1000800100c003c3007002
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 10663841477
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc0200f8003030400200c003c3007002
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 11943841477
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000cc03030700200c003c3004c02
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 15783841477
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e300c0c100c003c3007002
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17063841477
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e300c0c100c003c3007002
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 18343841477
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e300c0c100c003c3007002
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 22183841477
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e300c0c100c003c3007002
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 23463841477
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330083c0200304c0020c00830010f004003c000c00c30030f03301
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c0300c0c3303000f80c3e0cc0800c2303083003
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 24743841477
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc130cf03001cc004c03c000c00330000f0033c
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3083002cc00b3cc1cc3040cc10f304c002
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc330cf83003cc00cc03e0f30b3cc2000f8033e
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc03f00cff3cc3cc30c0cc30f30c003f
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 423841497
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e300403000f00c1
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 423905537
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe300cc0dc00803e30040c100c00f000f03c1
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 423985537
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe300cc3dc00803e30040c100c00f000f03c1
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 423841557
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e300403000f00c1
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 423841577
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020f0043301003040c3c000c00c30000f03001
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030c00c3c0300c0c003e30c0800c2303080c3e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 423841597
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc10f30430c1cc00400c1cc304033c30cf0003c000c00330300f03001
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c30030c30c30330cc33e0c00cc03e30008003e00cfb3003
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 487889217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03c00803e0304030300400d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 487905217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f00200f8003030400d00c00013004002
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 487913217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f00200f8003030400d00c00013004002
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 8167945217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300803e300c03d00c0c010307002
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 487969377
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f400020c0f403c1000f40c3d0cc0430010f00400cc000c000f00000400c1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c030cc0c3003003f800030300cc0c2000f8030203008cc0230c080c3e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 487969397
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3000103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f73c13f0403dc304cc13004f0103043c1
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecc0b0c2cf08002c00b3fd33f43fd3ff4302
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 487969577
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x2030f43c3d000f400c100f04303d0f00430010300400fc000c000f0000043f01
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f030f00c0f030c00c00fe0000c0c03000f803c230f080f0203008cc0233c080c3e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 2 3 2 0xc0), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 487969597
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cff30fc0ff00013fc03f0cfc30f000c00f033c00fc
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3d30f403dc0f433dcf04cc10f040c1cc04f01c304fc1
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecf0b0c20f0803ecc0b0020c08ffd0ff73fd00080c2
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cf030c0f3030f0c003c00c3fe03fb0fecff8c03
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 487985217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300080c02000f40c3d000083c010cc043001000c000010300400c1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c33030c00c0c030f00c003e030f800c200c08c302303080003
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 487993217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00b33d000b03d330403d0cf40c1cc04f01300403000070010c070c1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0c3c30f303300c3033c0c0030cfb33e00fb302030b0c2c0fb003
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 551841217
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c0303040303007002
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 8295841217
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f8c0303040303007002
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 9575841217
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e000cc03030400200c00013007002
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14695889217
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10334f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff33e300cf0300fb03ec00b302c30833e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14695993217
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30008cc020030400fd033f430010f0043c30000c030300fcc03f01
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f03c0c3f0300f0c30030300c0c3e30f08003e0000c3c03
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 21095857217
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf04001c0070f000c00f033c0c01
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff003c3f8003300f00200fb3cd03343cd00080fe
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 21095865217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300ff00200f80fe03043c100c00f03004c0d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 21095873217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00f80fec00c3c13034c0100c00f00307002
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 21095897217
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000cc0300f8002c0080fe00340c10f0400100c00f03004c0d
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 21095905217
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300ff00200f80fe03043c100c00f03004c0d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 21095913217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300ff00200f80fe03043c100c00f03004c0d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 21095977217
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03fc00803e03f83c130f4c0100c00f003040fd
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 21095985217
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300ff00200f80fe03043c100c00f03004c3d
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 21095993217
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c00f00fc00c1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fec00803e03f8c03
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 22375841217
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00f8c0303040303007002
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23655841217
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330803ecc080c2c30b0c13304f0100c0c010307002
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f3c0c03fc0fcc030c0c0030cfb33ec00f303
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 21223873217
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c03f0cfc00f000c0c30f0c30f0
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03373c103070c10f04fc1
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3fb0020f373cd3f3403e
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3300fc0ff
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 23783873217
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0020c30803cd0030430cd03f3433f00ffc030f0000c0f0300f3c03001
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc00ff033fc033303ccc003e00f080fc20c0ccc03f
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 743889297
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c00c303330cccc0300c00cc30330000c330303c0c0c330
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc1c330700c10c30730c10c007300130c30330cccc3000c1
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300fb0ccd33334c0020c33730cd0f3073cc1303340ccd
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf3333cf00f3303cc0cf30c0cf3033c0cf8c33e300cc00f3
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 743889397
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f30f3c033000c0c30f0c3330
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc103070c13304c01c03030ccc30f01
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c473tll c473tlr
noncomputable def c473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c00b302c308ccd3c340cdc334fcd
noncomputable def c473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300cf03330cf0fec0f833eccfb3fe
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trl.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trr.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 743889497
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc03ef33700230cc0c1fcf0c010cf0030f0c3c3c3cf0ccd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 743905217
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e30cf03ec00803e0cfb0c13304c0100c3c300304ccd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 8423913217
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007cf03fc3ff0f0c3f3000c303030c0cf0
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3c340cdc334fc103070c13304c0d
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833ecc0b0c2cf34fcdc00b3c2
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3f333cff8c330cccf33
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 21223913217
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007cf03fc3ff003c30f000c3c30fcc0cf0
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3c34ccd0f073c103070c13304fc1
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb03e0cfb33ec30b3c23f37002cc0803e
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0ccf3330ffb3fe30ccf33
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 743969377
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0430010030403f0000c0f0300fcc003cc
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc03fe0c0cc0f02033f43cfd30008003e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 743969397
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc30040c10fc0ff000c3c3033c00cc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303f83fe30cf00233f43fd3ff403e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 743969577
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc30040c10fc0ff000c3c3033c00fc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0fe0ff8c33c0083c233f43fd3ff403e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 743985217
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00803e0ff80c100c3c303004cfd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 4583993217
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00f80fe30ccc3d33f4c0100c3c300307002
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 16103993217
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc00803e30cc0c100c3c303004cfd
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 17383993217
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8cfdf3f7002f0040c100c3c303007c3d
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3333fbcfe30cccff
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 18663993217
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc03ef3f70020304030f0c0c0133f4c33
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 21223993217
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3303fc0fec00803e0ff8cfd0f04c3d3004030f0c03f00304ffd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 22503993217
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30cc0ff03fb00200f83fe33f43c130f4c0100c3c300304ffd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 8551841237
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c000c3007002
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 8551841257
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cfc0200f8c33c0080c1000800100c000c3004c02
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 8551841277
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033f00803e30cc002c008c0100c000c0304c02
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 8551841297
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f803330cf0023008c0100c000c0307c02
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 8551841337
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c000c3007002
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 8551841357
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cfc0200f8c33c0080c1000800100c000c3004c02
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 8551841377
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c033f00803e30cc002c008c0100c000c0304c02
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 8551841397
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f803330cf0023008c0100c000c0307c02
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 8551841457
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c003c3007002
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8551841477
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0200f8c33030700200c003c3004c02
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 8551841497
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c003c3007002
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 8551841557
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c003c3007002
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 8551841577
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c08f30233008c0023c008fc020cc0430010f004003c000c00c30030f000c1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0cc3c300f00ccc33330f03c0c3e0c0ccf0c23030830c2000f83c33
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 8551841597
noncomputable def c501tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2e8074a2b0006ca328aca2da074a2b089a01d28ac6ae8074a2b000681d28ac225a074a2b000201d28a4000000006000004a32180000928ca291ab681d28ac
noncomputable def c501tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b56003a925345800ea490001190c8040d5800ea494b56003a9268ba4a328ac0112000080489a4a328ac6adb28ca2b28b6ca328ac6ae928ca2b00000003201
noncomputable def c501tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590233151660) c501tlll c501tllr
noncomputable def c501tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d171946925745c651a49035719469252d5c651a495b571946925345ba51a495d16e9469252d5ba51a490112e9469240d5ba51a495b56e946924044c651a49
noncomputable def c501tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab681d25c6a2da074971a8ba000073a001a074971889681d25c66ada0001cea8b6800073a000800012380024a3248e225a0001c69aba000073a
noncomputable def c501tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588947391234) c501tlrl c501tlrr
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599204289097) c501tll c501tlr
noncomputable def c501trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe945a4c00046516936ae928c971a8ba4a325c601120019a4dab6ca325c6a2db28c9718006ca325c66ae8074971a8ba01d25c6225b28c971889a4a325c6
noncomputable def c501trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16d5ba519374d16e9464dc044ba519370356e9464dd2d5ba519374d16003a4dd745800e9370356003a4dd2d5800e9375b56003a4dc0003a51937
noncomputable def c501trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387888439) c501trll c501trlr
noncomputable def c501trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d160039b4d745800e6d303560039b4d2d5800e6d35b560039b4d6d5c6519374d1719464dc0d5c651937000119464dc044c6519374b5719464dd745c651937
noncomputable def c501trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1345c6516d35d171945b4c0d5c6516d34b571945b4d6d5c6516d34d16e945b4d745ba516d30356e945b4d2d5ba516d35b56e945b4c044c6516d3
noncomputable def c501trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18448979667) c501trrl c501trrr
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599265380663) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591096784326) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x251901d28ca2e9440070000), (unpackWindows 15 3 5 0x145d1aba1134a2dad5b4896800d5d169a2d6d5a5ab035602240020000), c501t⟩
theorem c501tlll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlll.values = true := by
  decide +kernel
theorem c501tllr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tllr.values = true := by
  decide +kernel
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590233151660) c501tlll c501tllr (by decide +kernel) c501tlll_closed c501tllr_closed
theorem c501tlrl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlrl.values = true := by
  decide +kernel
theorem c501tlrr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlrr.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588947391234) c501tlrl c501tlrr (by decide +kernel) c501tlrl_closed c501tlrr_closed
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599204289097) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trll.values = true := by
  decide +kernel
theorem c501trlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trlr.values = true := by
  decide +kernel
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387888439) c501trll c501trlr (by decide +kernel) c501trll_closed c501trlr_closed
theorem c501trrl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trrl.values = true := by
  decide +kernel
theorem c501trrr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trrr.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18448979667) c501trrl c501trrr (by decide +kernel) c501trrl_closed c501trrr_closed
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599265380663) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591096784326) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 9831889217
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc00d00c0c010307002
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 21351841237
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0200f8c3330040c100c000c0333002
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 21351841277
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00803e30cc0c100c00cc3007002
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 21351841477
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330ffc3e00f8c3e30cf002f0040c1f3f003003f0cfc3007c02
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 21351841497
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00803e30cc0c100c00fc3007002
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 22631889217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc337002c304cc10334c013c0733000c03303cc00c1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3fccf8c333ccc03ec0fb0c2cc0bf02f30833e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 23911849217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c33c0fbc0200f80fe30370c13304c0100c30300307002
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 25191849217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c008003e3c037f00d3000800c13c3043001000c3c030cc007f0c1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff03fff3f30c0ff303fcc0cc03f30c3fbf0fe0c0ccf3f3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 1063841237
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00200f8c0100c000c03300c1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1063905257
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc3300f8002c0080fe00340c10f040cc00c00f03004c0d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 1063953257
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00200f80c100c00cc300403d
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 1063985257
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc0cfe0c0cc003e3000800c2003f8303d00f04003d0c0040030033c000cc00304333d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1063841277
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c00803e300403003300c1
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 2343841297
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0c100c00cc3007002
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 8743841297
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0c100c00cc3007002
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 16423841297
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc3007002
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 17703841297
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e30cc0c100c00cc3007002
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 18983841297
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc3007002
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 22823841297
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc0c100c00cc3007002
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1063905337
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x42cc70f593725000042cf59370f300000043de6937210010b3000064dc9400000079a4dc3c4000001000064dc2c0000000000000c00000000f790243000000000064dc3c4000042c019370f30
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x42cc95370f7986900010b70f790889400001064dc3de2d00000459370f78b4000001a4dc3c4010000000000031004000001e4090c40100000019370f100442cc94000001819
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 73392401155073) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x479a4dc2cf8000001370f790120000043de42284b8000010019370b3e2cc9580000001808000010000000b0e00010b3de69331c4000485c3de414890042c40000001808000010f79024b0e
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x42cc95370f5936300010b0000064c4c000485c3de6935310b3250000064d8cb3256164dc3d67a0042cc0000069538010b31c3de6a54e2cc95819370f59e8000001c3de40903
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5089722824628802) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 73392407759985) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x4dc3de79a4dc3d64dc0064dc70f79a4dc3d63de69370f59300019370f79059370f19370f3de409000006000000), (unpackWindows 6 4 6 0x10b3250001210042cc00010b000004000000), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 3) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 3) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 3) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 73392401155073) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 3) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 3) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 3) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5089722824628802) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 3) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 73392407759985) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1063945337
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c013c04cccf330c01fc300cc0c3330c3c330cc
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c308cfdf3f7002f3040fd03070c133070fd
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccff3e30cfc330cfb33ec0f8c3ef0f8f3e
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1063985337
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x11360f6cb4011d3db415552cc840000586400004090c40100001360f1004010b3db41f250042c00001004010b19360f3010b3001936210000019360f100000000000c0000006d02430000010019360b000000000c401
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x10b000193132cc8400064d6c00046d055d760001064d82cf842cc0001a14e00000f6d0240c00046d024b0e0000183db4048c8560000060200474f6d055f442c4000006020001000002c3800046d07dd2e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146762873953) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x60f6c64d80064cf6d04d83db409000180000), (unpackWindows 5 3 6 0xb32110b30010b000100000), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146762873953) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 1063905357
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0cc3433010030403c1033303001000c00cf0003300301
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330cccc00fe033f8303333308003e00308c0c2033080c3e
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1063953357
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30010cf300fcc0ff3030cc000c00cf00033003cc
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0020ccf40f3d0fcf4303d03c0400c100f04033d
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333033f830333c0cc003e0330803c203f0800fe
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf3f30ffccfcf30c3ccf0f30f3cc33f3
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1063985357
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f400c100f043001000c00cf0003300301
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cfe0c0cc003e3000800c20330800fe
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 1063857377
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4340000100400000000c4011163533935601658d4ce4d5802a06801937231659e7106552800010019370d0011e710655280000000000c0000007102430011679c41954a0010d4ce4d580
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x59e2864ce8134011e4ce4ca5510d8064dc6905636019371a4111e2864ce8134459639355e3559658e4d578d4000439355e3581a8c00006864010d4dc4202500458e4d578d5e2a00064da39
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1083229185) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x11c409343800001937101210d1000001809a8da00000602000100000343801164195567911659065559e5658d4dc420655967933932954458d4dc4206500011065559e5659641955679
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x11e293710660d678a4dc4198381a8c00064dac43601933936b58d8064ce4dacd81a0064ce72000013710240d659671064d5600459c4193558459671064d5678a8064dc41a8010d00019313
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184829622723406) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 76546197211733) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x64dc7106533930064d371019339c409000180000), (unpackWindows 18 3 6 0x81a8d636010d81e2a059678459e00478a81a59658459600459658d11634010d59e28478a000100000), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1083229185) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184829622723406) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 76546197211733) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1063865377
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d30008300d0030403c10f03430010f00400cc000c000f0033303301
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc3333033f83033030cc003e030f8c0c200c08c3023330800fe
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
