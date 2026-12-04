import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1631M : Machine 4 := unpackMachine4 25443313277
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25ed201cdb357d6cf00000003201012757d6cf276ca5f5b3ccdb297d6cf276cd5f5b3ccdb20026cf00498009b3c9db20026cf276c8000180000000006000438000180cdb20000600049a5f5b3c
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x804be6d80023eaf9b624ec000329ad9b55eb8e500080000e3ad9b0000ca6b66c97ae396d9b00038e524ec97ae39400255eb8cd0008000e27400225eb8cd24ec000e39493b55eb8e5
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90100225) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9da2fabeabf368beafaafcda204beabc048812faaf9da204beabc048beafaaf000004bda4e768800048fcda2000123ed9b3eafcd6b66c04bf35893b3eafcd60122000123c0003eaf693
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9db2fabd76f36cbeaf5dbcdb204bd76c049812f5db9db204bd76c049beaf5db24ed57d5f1ed9b25f57c7000957d5f1c00225f57c724ec0025f1ed9b00097c724ec97d5f1ed9b55f57c7
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536909767) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634314226902) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afaa5f57d5e04bc0048000), (unpackWindows 7 3 5 0x19b6676cdb3624ec024c0020000), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90100225) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536909767) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634314226902) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 25443313457
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe000f803fe3cff400fd3c3f4fffd03f043ffc0030430fc000c030300cff0f03d
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc00ff3c3fc303f00fcc0ff3fc0fc33ff
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 25443313477
noncomputable def c1633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b7cae6bbcccdf2b9aef3337ca5ebbcc012a97aef32b7ca5ebbcc012ab9aef3004a8009bbcadf20026ef2b7c8000180000000006000438000180cdf2000060337c8009bbc
noncomputable def c1633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9bbd73cae256f35cf2baf9b812fcaebe6e000329895b812fcae256ef5cf2baf9b80038e500080000e38002000389d000097b48040002e6d201256e000e39495b8000ca6
noncomputable def c1633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1633tll c1633tlr
noncomputable def c1633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9b80097c7000897ae75c00200097c70000f5cda4c0004d73693256e0025f1eb78800048fcde2000123c0024d73ab6000804bead80023d73ab60122000123c000012f693
noncomputable def c1633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x95bae6b9e7be6eb9ae79c95ba5eb9e7adf335cd77f37ccd735dfbe6e97ae79eb7cbd735dfcdf2f5cd77f37c812f5df012a04bd77eb7c812f5df012af5cd77c04acd735df
noncomputable def c1633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585546199) c1633trl c1633trr
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638334638) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135cdeb9812f5cd697ac0048000), (unpackWindows 7 3 5 0x19be6b7cdf37256e02540020000), c1633t⟩
theorem c1633tll_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tll.values = true := by
  decide +kernel
theorem c1633tlr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tlr.values = true := by
  decide +kernel
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1633tll c1633tlr (by decide +kernel) c1633tll_closed c1633tlr_closed
theorem c1633trl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trl.values = true := by
  decide +kernel
theorem c1633trr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633trr.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585546199) c1633trl c1633trr (by decide +kernel) c1633trl_closed c1633trr_closed
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638334638) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 25507633217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3fd0f080c100c0c3003f403e
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 25508273217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc00c103f4f3000c0c300cc0cf0
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f00f833e0fccf3f
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 25509233217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ffd0fc80fd00c0c300304cfd
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 35329257
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc003043ff00c33033cc00fc033f0000c030300c3c00ff0
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff8cffd000f803fe00ff4c3fd300f400fd303f40ffd
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 35329277
noncomputable def c1638tll : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 9 0x1f1fe7e7004703f9c1f1c0fe70047f9f9c00000fed000000030011c000c07c7000300003e7ed0
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 8 0x9fb40400000d010003fb40411e7e73c7c7003cf011cfe73c7c73f9cf1f1e7e73c
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 297799484) c1638tll c1638tlr
noncomputable def c1638trl : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 8 0xc7c9f9f740127e7dd47c9f9f751f0fe7dd47c003f771f000fdd0043f9f771f0fe7dd
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 4 4 8 0x4f9f7bb1f3e7de600403f7bb1f00fde647c00073b1f0001ce47c03f7991f3e7de6
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 16777678) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 4 16781277) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 4 0xf9f03f9f93f9003000), (unpackWindows 6 3 4 0xc7c47c7c7047004000), c1638t⟩
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  decide +kernel
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 297799484) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  decide +kernel
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 16777678) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 4 16781277) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1315329297
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303040fc1cc33000c1c030703f030fc03030000c3003000fc030cc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003f003e00ffb03fe003f700fd33f043fc1cff04003e
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 2595489297
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730ccc000400c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040002
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 2595649297
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc100007000100304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040002
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 2595809297
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730ccc000400c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040002
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 2596289297
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c103f0400c1cc3330001c030703f030fc03030000c3003000fc030cc
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00fc00f803fec0ffb00fd0000b3fc133f043fc1003f4003e
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 2596449297
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc100007000100304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040002
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 2596609297
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13250000201013b887aac0044800396c01130f565b00007abb790000000006000448000180000001ede4004e9a1eab0
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000048e4c946c42de53256310b7992880000c0800243d5df500003dbc804000576f2010008000f69532500d0b79
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ab1b18c420009eaed2fa4ab0006c4292ac03631088996310f2a00090f33a9889900d0f2a22646c43ca8002007b4be
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2265887955c899000050f2264687955d3251b1885a01126879928044e21e64a4c940362169325631885a
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519907535938) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315602196498) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x310f1a1ef57601ef18c1b1801b10f571881b1001a000180018000), (unpackWindows 5 3 5 0x11324c9402240020000), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519907535938) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315602196498) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 2597089297
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730ccc000400c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040032
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 2597249297
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103f073001c0004300100304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ffb00fd000cb3fc133f043fc1003f4c032
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 2597409297
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c1c000400c103f04c3f00c33003f0000c03030c0fc330cc
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ff830323c0cb00fdcff0400fd000cbf032
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 2598049297
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c103f0730ccc000400c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fe003f700fd33f043fc1cff040032
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 2598209297
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1090000d4747cc240007519047d60076616831f5801d985a0011f1d38d63c0000000000c000109000003000000000dd4441f31f1d38d63c
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14684000007020047c76613165f31f1d984c5950a1000001c0800040000dd25254680000100400000000c4010000037511005f59a0001d94d
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163870182212609) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1091d38cf521095001d38ca8c2540074e32a0001000dd251847cc4e33df262542800074c48951a0001d3120001138cf7c98c7cc4e33df26
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x31f5801d36a3cc25400001a1f11f5801d36a3cc7cc007649861095001d38da8c2540074e36a11f3001d92618425400000a0f
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 548695447228242) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179871502) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x74e30037401d90074c00070000c0000), (unpackWindows 14 3 6 0x7cc7c011f25468c7d611f58c25410950c7cc11f30950a7cc240109000100000), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163870182212609) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 548695447228242) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179871502) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 3875489297
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0730cc0030700c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03fec0ff8c3fec03f700020ff073fc1003f4003e
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 3875649297
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10000400c1c0304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fec03f400020ff073fc1003f70002
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 3875809297
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0730cc0030700c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003c003e00ffb03fec03f400020ff073fc1003f70002
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 3876449297
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c00f003f70002000f8c0010030403f0000c030300c3300fc1
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 3876609297
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3003c3002c0008c002000f800c103f0403f0000c030300c33000fd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 3877089297
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0730cc0030700c1c0fc0c3f0000c0303000fc030cc
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c03fec0ff8c3fec03f700320ff073fc1003f4003e
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 3877249297
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc10c007300100304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ffb00fdc00cb3fc133f043fc1003f4c032
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 3877409297
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f04cfc10030700c103f04c3f00c33003f0000c03030c0fc330cc
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ff830323c0cb00fdcff0400fdc00cbf032
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 3878049297
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10030700c130304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe3003f003e00ffb03fec03f700320ff073fc1003f4003e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 3878209297
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff04cfc10ff040fc10030700c1c3f0433cc0c33330ccc0fc000300c0c003f030fc333cc
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf33ff8c00f03ffb03fe30ffb0ffec00fb33f2000f8c0f2c03f700320cfc803fe
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 7715329297
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c00fd000f803fe0c33000c1000c0303000fc00fc1
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 8995489297
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c1303073001cc33030010030703f030fc03030000c3003000fc030cc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe3003c03fe000fb003ec0ff800fdc03f43fc1c3f04cfc1cff04c002
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 8995649297
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c03043001000070001cc004c3f00c33003f0000c03030c0fc330cc
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe3003c03fe30008003ec0ff800fdc03f43fc1c3f04cfc1cff040002
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 8995809297
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0400c10c0073001c0304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ff80002c000800fd0ff073fc1c03f4c002
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 8996289297
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c00f003f4c002000f830010030403f0000c030300c3300fc1
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 8996449297
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c00f003f4c002000f830010030403f0000c030300c3300fc1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 8996609297
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3003c3002003f4c002000f830010030403f0000c030300c3300fc1
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 8997089297
noncomputable def c1668tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3aaa000dd12aaa80037443aab16c5aa2aaa80716a8010f16c5aa2aaac5b16a8010e01c5aa00000073690000116cda40eaa8000180000000006000438000180aaaa0000600eaa80716a8
noncomputable def c1668tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2362d99d010e00214e4002000399d000039b4804000366d201000838b66740438e2d74c010ed8b5d32aaab62d744aaaa38b5d10eaab62d744010e000dd300000003201
noncomputable def c1668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1007855785796) c1668tll c1668tlr
noncomputable def c1668trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5554d8b6354002000038e555438b635555500038d521d438b6354875362d8d5aaaad8a14e4043b6285393aaad8a14e4eaa8e28539aaaa00214e40438e28539aaaa38a14e487500038d5
noncomputable def c1668trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x87745b1437555d16c50dc877007143721dc000103d557000040f555c01c50dd55545b1aa2000801cced95550071aa255540002a888750071aa221d516c6a8800245b33b6
noncomputable def c1668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581162764962) c1668trl c1668trr
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1007840953657) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b6601ce2d880716c5a38b40018000), (unpackWindows 7 3 5 0x15554eaaaaaa21d4021c0020000), c1668t⟩
theorem c1668tll_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tll.values = true := by
  decide +kernel
theorem c1668tlr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tlr.values = true := by
  decide +kernel
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1007855785796) c1668tll c1668tlr (by decide +kernel) c1668tll_closed c1668tlr_closed
theorem c1668trl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668trl.values = true := by
  decide +kernel
theorem c1668trr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668trr.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581162764962) c1668trl c1668trr (by decide +kernel) c1668trl_closed c1668trr_closed
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1007840953657) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 8997249297
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3003cc03203f0400fd000f83001cc00403f0000c030300c33000c1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 8997409297
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c003e00ff8f032300cb3032fc0c80fc1cc00400c10c33000300c0c003f00c00400fd
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 2) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 8997889297
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0400c10c00433cc0ff3033010ffc033f003fc030f0000c0303000fc030cc
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3003c03fe03ff8c0cf33fc8c0f230fc80ffd003f403fd300c8003e
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 2) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 8998049297
noncomputable def c1672tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26e980756b8000156d5a4004380756b83ba601d5ae26e980001800000000060004380001803ba600006000000075690
noncomputable def c1672tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ba63ab61500438ead8543ba63ab6150ee980038543ba756d5ae26e9d5b56b8010e000e1526e98003854
noncomputable def c1672tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18209265336) c1672tlll c1672tllr
noncomputable def c1672tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8dab6a740020003a9d00083ab6a740000ead2013ba6dab61526e9b6ad8540000000c80400036ad201
noncomputable def c1672tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ba6daddca4043b6b77293ba6daddca4ee98eb77293ba6005dca66e98017729010e3addca66e98eb7729
noncomputable def c1672tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119489321) c1672tlrl c1672tlrr
noncomputable def c1672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18176727124) c1672tll c1672tlr
noncomputable def c1672trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ba6daa1504043b6a85413ba6daa1504ee98ea85413ba600215066e98008541010e3aa15066e98ea8541
noncomputable def c1672trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74d40002e88002000038e21d40002e8887736adacd74dc000eb348770eadacd74dc3ab6b35d3736adacd
noncomputable def c1672trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581699648205) c1672trll c1672trlr
noncomputable def c1672trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21dc01d677887700009de74dc000277800200753b674d401d6e8887555b5ba274d556d6e8800255b53b6
noncomputable def c1672trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74e156d50ddd38007543721e156d50ddd38000040f21dd56d6779d3755b59de21e0000103c8780075437
noncomputable def c1672trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007629257182) c1672trrl c1672trrr
noncomputable def c1672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 581163244450) c1672trl c1672trr
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119427393) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 7 3 5 0x1374cee9ba6e21dc021c0020000), c1672t⟩
theorem c1672tlll_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tlll.values = true := by
  decide +kernel
theorem c1672tllr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tllr.values = true := by
  decide +kernel
theorem c1672tll_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18209265336) c1672tlll c1672tllr (by decide +kernel) c1672tlll_closed c1672tllr_closed
theorem c1672tlrl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tlrl.values = true := by
  decide +kernel
theorem c1672tlrr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tlrr.values = true := by
  decide +kernel
theorem c1672tlr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119489321) c1672tlrl c1672tlrr (by decide +kernel) c1672tlrl_closed c1672tlrr_closed
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18176727124) c1672tll c1672tlr (by decide +kernel) c1672tll_closed c1672tlr_closed
theorem c1672trll_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trll.values = true := by
  decide +kernel
theorem c1672trlr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trlr.values = true := by
  decide +kernel
theorem c1672trl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581699648205) c1672trll c1672trlr (by decide +kernel) c1672trll_closed c1672trlr_closed
theorem c1672trrl_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trrl.values = true := by
  decide +kernel
theorem c1672trrr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trrr.values = true := by
  decide +kernel
theorem c1672trr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007629257182) c1672trrl c1672trrr (by decide +kernel) c1672trrl_closed c1672trrr_closed
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 581163244450) c1672trl c1672trr (by decide +kernel) c1672trl_closed c1672trr_closed
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 2) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119427393) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 8998209297
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3003c30f2003f4c032000f830010030403f0000c030300c3300fc1
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 10275489297
noncomputable def c1674tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf03cdb36c03c0e01cdb00043cdb36c081d536cea820750073aa021d536cea8004380736c081d40002a800004db369021d40002a80f038000180000000006000438000180000001cda408750073aa0
noncomputable def c1674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21e039b66760780e6d99d81e0000e674002000399d21e0000e6740020e6d99d000039b4804f03b66d74c0000000c804f038e6d74c3c0e000dd300438e6d74c010ed9b5d30000366d201
noncomputable def c1674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119407436) c1674tll c1674tlr
noncomputable def c1674trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c0e00214e80438e6853a000936cced8002000038e000801cced8043800853a010ed9d60a40438e758293c0e39d60a4043801582921e0d9b6676078366d99d3c0e00560a4f03b675829
noncomputable def c1674trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21dd36cd0de0774db343721dc01cd0dc877000040f81dc000103e077007343721e136ccf5887800733d681e001ccf5887800003d6010ed9a14e8f03b66853a81e00000f5a0784db33d6
noncomputable def c1674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031746782522) c1674trl c1674trr
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 593942941) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d980736cda39b40018000), (unpackWindows 6 3 5 0x207810f03c0e021c0020000), c1674t⟩
theorem c1674tll_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tll.values = true := by
  decide +kernel
theorem c1674tlr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tlr.values = true := by
  decide +kernel
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119407436) c1674tll c1674tlr (by decide +kernel) c1674tll_closed c1674tlr_closed
theorem c1674trl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674trl.values = true := by
  decide +kernel
theorem c1674trr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674trr.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031746782522) c1674trl c1674trr (by decide +kernel) c1674trl_closed c1674trr_closed
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 593942941) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 10275649297
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0400c100004c001c0304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fe3003c03fecc008003ec0ff80002c000800fd0ff073fc1c03f43002
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 2) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 10275809297
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc10ff040fc10030700c1c3f04c3f00c33003f0000c03030c0fc330cc
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c00f000f803fec0ff8c0020c0080002003f700fdc000b3002
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 10276609297
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3003c00fd0c008003e0c33000c1000c0303000fc00fc1
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 10277089297
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000fc033f03cfc030f0000c030303c0c0f0f0
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0ff3000c103f0433cc3ffc030cc00f300fcc
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3200cc8333203cc83ffd00ff433fd03ff43032
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c00cf00ff80ffe3003cc0cf
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 10277249297
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c003e00ff83032300cbc032cc0c80fc13c00400c10c33000300c0c003f0cc00400fd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 10277409297
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe3003ff0320c0c8f032000f800c103f0403f0000c030300c33000fd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 10278049297
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe3003c00fd0c0c8003e0c33000c1000c0303000fc00fc1
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 12067329297
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033003c00fd000f803fe0c33000c1000c0303000fc00fc1
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 14115329297
noncomputable def c1683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10f35cd6e004380735b83b9201cd6e12e480735b84b92000060000000716900000000060004380001803b9200006000004d71690
noncomputable def c1683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b92b9add30ee48e6b74c4b9239add30ee4ae6b74c010eb9add10ee4800374c4b9335cd6e00438003744010e39add112e4800374c
noncomputable def c1683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023491388856) c1683tll c1683tlr
noncomputable def c1683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21dcb9ae695c9700039a521dc39ae695c970e6b9a5000839ae2740022e6b89d000038b48040002e2d2010008000e27487700039a5
noncomputable def c1683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1c974d734af21dc01cd2bdc9700734af21dd35cd2bc877000048f00080000e3800200713b6000935c4ed9c97000048f
noncomputable def c1683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964727777701) c1683trl c1683trr
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae601ce6b880715cd639ac0018000), (unpackWindows 7 3 5 0xe4b887725c93b92021c0020000), c1683t⟩
theorem c1683tll_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tll.values = true := by
  decide +kernel
theorem c1683tlr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tlr.values = true := by
  decide +kernel
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023491388856) c1683tll c1683tlr (by decide +kernel) c1683tll_closed c1683tlr_closed
theorem c1683trl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trl.values = true := by
  decide +kernel
theorem c1683trr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trr.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964727777701) c1683trl c1683trr (by decide +kernel) c1683trl_closed c1683trr_closed
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 15395489297
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c103f0400c1cc3333001c030703f030fc03030000c3003000fc030cc
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c03fc00f803fec0ffb00fd3000b3fc133f043fc1003f4003e
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 15395649297
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c103f07300100007000100304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c03f000f803fec0ffb00fd0000b3fc133f043fc1003f4c002
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 15395809297
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc1cc00400c1c0304c3f00c33003f0000c03030c0fc330cc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8c03f000f803fec0ff80002c000800fd0ff073fc1c03f4c002
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 15396289297
noncomputable def c1687tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0c3f00cfc003f0000c03030cc0c303f0
noncomputable def c1687tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33300cc303333ff0c3fc0cff00ffc000cc
noncomputable def c1687tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1687tlll c1687tllr
noncomputable def c1687tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f300fccc3f3033cc00f3303cc30f3333cc
noncomputable def c1687tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f040fc1c3f0400c1cff303001cc00700c1
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1687tlrl c1687tlrr
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1687tll c1687tlr
noncomputable def c1687trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f4c0fd0c3f400fdcff04303dcc0f700fd
noncomputable def c1687trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb3ffd30008cffdccff40ffdc3ff43ffd
noncomputable def c1687trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1687trll c1687trlr
noncomputable def c1687trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff0ffec0ff8c3fe03ff8cffe
noncomputable def c1687trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1687trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1687trrl c1687trrr
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1687t⟩
theorem c1687tlll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlll.values = true := by
  decide +kernel
theorem c1687tllr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tllr.values = true := by
  decide +kernel
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1687tlll c1687tllr (by decide +kernel) c1687tlll_closed c1687tllr_closed
theorem c1687tlrl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlrl.values = true := by
  decide +kernel
theorem c1687tlrr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlrr.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1687tlrl c1687tlrr (by decide +kernel) c1687tlrl_closed c1687tlrr_closed
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trll.values = true := by
  decide +kernel
theorem c1687trlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trlr.values = true := by
  decide +kernel
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1687trll c1687trlr (by decide +kernel) c1687trll_closed c1687trlr_closed
theorem c1687trrl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trrl.values = true := by
  decide +kernel
theorem c1687trrr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trrr.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1687trrl c1687trrr (by decide +kernel) c1687trrl_closed c1687trrr_closed
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 15396449297
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe300fcc00203f0400fd000f83001cc00403f0000c030300c33000c1
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 15396609297
noncomputable def c1689tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030fc033f0ccfc003f0000c03030cc0c303f0
noncomputable def c1689tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc330c0cc0c33000cc33fc03ff0cffc300cc
noncomputable def c1689tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1689tlll c1689tllr
noncomputable def c1689tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fccc3f30cfcc0ff3333ccc0f30c3cc0cf300fcc
noncomputable def c1689tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff04cfc10ff040fc1cc00400c1c03070fc1
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1689tlrl c1689tlrr
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c1689tll c1689tlr
noncomputable def c1689trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdcc3f433fdccff4c0fdcc0f400fdc03f430fd
noncomputable def c1689trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fb3002000f8c00233ff43ffdcfff43002
noncomputable def c1689trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c1689trll c1689trlr
noncomputable def c1689trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f33ff8003fc00fc0ffe00ffb03fe30ffb0ffe
noncomputable def c1689trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1689trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1689trrl c1689trrr
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1689t⟩
theorem c1689tlll_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tlll.values = true := by
  decide +kernel
theorem c1689tllr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tllr.values = true := by
  decide +kernel
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1689tlll c1689tllr (by decide +kernel) c1689tlll_closed c1689tllr_closed
theorem c1689tlrl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tlrl.values = true := by
  decide +kernel
theorem c1689tlrr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tlrr.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1689tlrl c1689tlrr (by decide +kernel) c1689tlrl_closed c1689tlrr_closed
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trll_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trll.values = true := by
  decide +kernel
theorem c1689trlr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trlr.values = true := by
  decide +kernel
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c1689trll c1689trlr (by decide +kernel) c1689trll_closed c1689trlr_closed
theorem c1689trrl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trrl.values = true := by
  decide +kernel
theorem c1689trrr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trrr.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1689trrl c1689trrr (by decide +kernel) c1689trrl_closed c1689trrr_closed
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 15397089297
noncomputable def c1690tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc0c3f00cfc003f0000c03030cc0c303f0
noncomputable def c1690tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33300cc303333ff0c3fc0cff00ffc000cc
noncomputable def c1690tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1690tlll c1690tllr
noncomputable def c1690tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f300fccc3f3033cc00f3303cc30f3333cc
noncomputable def c1690tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f040fc1c3f0400c1cff303001cc00700c1
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c1690tlrl c1690tlrr
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1690tll c1690tlr
noncomputable def c1690trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f4c0fd0c3f400fdcff04303dcc0f700fd
noncomputable def c1690trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfb3ffd300c8cffdccff40ffdc3ff43ffd
noncomputable def c1690trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1690trll c1690trlr
noncomputable def c1690trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff0ffec0ff8c3fe03ff8cffe
noncomputable def c1690trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1690trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1690trrl c1690trrr
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1690t⟩
theorem c1690tlll_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tlll.values = true := by
  decide +kernel
theorem c1690tllr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tllr.values = true := by
  decide +kernel
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1690tlll c1690tllr (by decide +kernel) c1690tlll_closed c1690tllr_closed
theorem c1690tlrl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tlrl.values = true := by
  decide +kernel
theorem c1690tlrr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tlrr.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c1690tlrl c1690tlrr (by decide +kernel) c1690tlrl_closed c1690tlrr_closed
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trll_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trll.values = true := by
  decide +kernel
theorem c1690trlr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trlr.values = true := by
  decide +kernel
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1690trll c1690trlr (by decide +kernel) c1690trll_closed c1690trlr_closed
theorem c1690trrl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trrl.values = true := by
  decide +kernel
theorem c1690trrr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trrr.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1690trrl c1690trrr (by decide +kernel) c1690trrl_closed c1690trrr_closed
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 15397249297
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff8c03f003f4c032000fb30010030403f0000c030300c3300fc1
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 15397409297
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f000f803fe3c0c8c032cc0cbf03203f0730010030403f0000c030300c33000fd
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
