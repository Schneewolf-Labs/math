import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1660M : Machine 4 := unpackMachine4 76317577
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038265ee03d6ea6f7b80f5ba9549803d6ea40004723281000003d5e564cb80f5ba9bdd4001eb224c50007ac865d4001eb200028007aa8000000006000005639180001003d62f00000003281
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac65980001eaf40365ee001d5595260007556932e001d55af7b800755600007ac7289975000091ebdd40002478002d63950ebaa40000e08002800050e93140002478aa900f5646
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694633034626) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bdd97bc9972aa4a932f7532ea931402a80028000), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694633034626) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 76317597
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff703230383fc00c0cf003f00f1
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 140317217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f03230380fd00c0cf003c43fd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 204317217
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff400320cfc4f3f1fcfc430f0003c4c0f0000c000f0f03c003f1
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f0c30ce3c33bf0cef0038300e300c8000e3003800ce
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 7948317217
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf303b0f2cfc8f0ec0c80f10ff4cf000c03303fc3332
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 10508317217
noncomputable def c1665tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32818554001e702b5500079c0015479e670150500079c0000000006000004dd7180000a001e6a0b5500079c0
noncomputable def c1665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382856a03ceaa6b5a80f3aa9000b3cceaa550a80f3aa9000003cda56aa800f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61747841) c1665tll c1665tlr
noncomputable def c1665trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aa8000754ead5400020780001e6eba22aa003cf2e9505000081eaaa00000e08002800050e000b375d43a155000081e
noncomputable def c1665trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1003cdcdcb5500f3866000079b500c05a9e7954e2d6a001d53a15a800754ead6a001d5380551e6e85e
noncomputable def c1665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445927613774) c1665trl c1665trr
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120413058) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf3ccdd701e679b80038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c1665t⟩
theorem c1665tll_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tll.values = true := by
  decide +kernel
theorem c1665tlr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tlr.values = true := by
  decide +kernel
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61747841) c1665tll c1665tlr (by decide +kernel) c1665tll_closed c1665tlr_closed
theorem c1665trl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trl.values = true := by
  decide +kernel
theorem c1665trr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665trr.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445927613774) c1665trl c1665trr (by decide +kernel) c1665trl_closed c1665trr_closed
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120413058) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 15628317217
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffc0c8c0e0f0ccfd0ff40f100c0cf030f4ffd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 16908317217
noncomputable def c1667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c1667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1667tll c1667tlr
noncomputable def c1667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf38fceff3bcce033b0ce33383ce
noncomputable def c1667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3f0ffc303fc3ff
noncomputable def c1667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c1667trl c1667trr
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tll_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tll.values = true := by
  decide +kernel
theorem c1667tlr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tlr.values = true := by
  decide +kernel
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1667tll c1667tlr (by decide +kernel) c1667tll_closed c1667tlr_closed
theorem c1667trl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trl.values = true := by
  decide +kernel
theorem c1667trr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667trr.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c1667trl c1667trr (by decide +kernel) c1667trl_closed c1667trr_closed
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 20748317217
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab003ceaa40550000382c56a03ceaa400000f3695ad6a03ceaa558a80f3aa90000000ca0715500079c05614001e70000280079a8000000006000001e6fba0ad54001e7000004df7281
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e6d403001003cdedcaac000754ec56a001d53958a800754e000a79bd579585000081e015403cf0fab55000081ec2a00000e08002800050ec554000207ab5a800754e
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0xaac2b15c56b5ad558562aaad5402a80028000), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 23308317217
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aa80000382543003ceaa40550000382c56a03ceaa400000f3695ad6a03ceaa618a80f3aa90000000ca0715500079c08614001e70000280079a8000000006000004df7180ad54001e7000003ee3281
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b500c00400f37b75430001d53b15a800754e862a001d5380551e6f85e2aa003cf0fa185000081e000079bee8ab55000081e000a0001438002cdf750ec554000207ab5a800754e
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3343632040834) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4df701e679bc0038000), (unpackWindows 11 3 5 0xa86218ae2b5ad6a554218562aaad5402a80028000), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3343632040834) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 396317217
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3f2cccb0f230380f10ff4cf000c03303fc3032
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 460317237
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0f0ccf20ff70323fc83cc0cc400c00c0cf003300f1
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 460317257
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc80f103f43cc00c0cf00cc43fd
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 460317277
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff400323cfc403f10cfc7f3f103cc430f003f30c0f0000c000f0f03c000f1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f380fc3fc33830ce3c33803ce0c038c00ef00383ff2300c833f20003800ce
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 460317337
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff433103c4ff000c033033c03cc
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3f2cccb0f233c8ff2
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 460317357
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00f303fd
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 460317377
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca065950007bd0ce54001ef40055476dbd0000a001eea29250007bd0000000006000006dc7180000178edc50b950007bd0
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540000e0a59c80f7ca9ce7203df2a4002edb7ca9017203df2a692c80f7ca9000178a0a0400000f7895a52403df2a4b9c80f7ca9
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c1676tll c1676tlr
noncomputable def c1676trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e5578ee8db3950000a1e01551dba8780029ef1da2000bb71d43a9250000a1ecaa80000e08000476e382000a000143a5950000a1e
noncomputable def c1676trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef1403ce72001d57805cc76d55ecaa87bc69b8b9c800755e552803de51a949000755ea4b2001d57a59c800755e
noncomputable def c1676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927604410) c1676trl c1676trr
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc7603dcf78c76e8edbb71c0038000), (unpackWindows 15 3 5 0x19ce659c9739a4b202e554a6554a5259caa595172aa49402a80028000), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676trl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trl.values = true := by
  decide +kernel
theorem c1676trr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trr.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927604410) c1676trl c1676trr (by decide +kernel) c1676trl_closed c1676trr_closed
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 460317397
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43fd03303cc00c0cf03fc0031
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c3830333cb3f2ccc8f32c3c8ff2
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 460317477
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdee03d6ea40550000382942e03d6ea400000f57956ca003d6ea617b80f5ba90000000ca061750007ac8bdd4001eb200028007aa80000000060000055f96949414001eb2000055e8281
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x69eaf96600007abd00e17b80075566ca0001d55a50b8007556bdee001d55af75000091e000a7abf28a505000091ebaa40000e08002800050e85d400024780d900f583e
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 11 3 5 0x17bde17bca170364d940006deea85d528280028000), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 460317537
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a59c80f7ca9ce7203df2a594900f7ca9000178a0a0400000f7895a4b203df2a400000032819654001ef433950007bd0000a001eea0000000018000011dbc6000005e3b794a494001ef400006de3281
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef1403ce72001d578aa61ef1a6ea4b2001d5794ca00f79466524001d57a59c800755e000a7bc768a5950000a1ece540002878002c76f50ecaa80000e08002800050ea49400028780555e3b63e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1d80f73de31dbc0038000), (unpackWindows 12 3 5 0xce732ce692ca994652455333954b2aa49402a80028000), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 460317557
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382967203df2a739c80f7ca9652403df2a4000476f281000003de25692c80f7ca90000000ca065950007bd0ce54001ef400028007ba8000000006000005e3b794a494001ef400005e28281
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1587bc69b80001ef14039672001d579949000755ea4b2001d57b39c800755e000b78ed8fb3950000a1e000a7bc768a9250000a1ecaa80000e08002800050e96540002878aca00f7946
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519535190914) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5e3b01ee7bc40038000), (unpackWindows 11 3 5 0x19ce659cd2592b28ca48056672a965549280028000), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519535190914) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 460317577
noncomputable def c1681tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca065950007bd0ce54001ef400028007ba8000000006000006de7180000178ede529250007bd0
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x92a80000e0b39c80f7ca901540000e0a92c80f7ca9000178a0a0400000f7895652403df2a659c80f7ca9
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c1681tll c1681tlr
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bc500f39c800755e55187bc69ba92c800755ea32803de519949000755e9672001d5780029ef1da2ce540002878055476fa1ea4940002878000476f382000a0001438002ede750e96540002878aaa5e3b63e
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481607865218) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178ec07b9ef18edfb79c0038000), (unpackWindows 13 3 5 0x6739967349668ca15546524aa333954b2aa49402a80028000), c1681t⟩
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tll.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlr.values = true := by
  decide +kernel
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481607865218) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 460317597
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00ff03fd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 524317217
noncomputable def c1683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32817554001e702b5500079c0015536de7020e500079c0000000006000003507180000a001e6a0b5500079c0
noncomputable def c1683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382756a03ceaa6b5a80f3aa9000adbceaa60ea80f3aa9000003cda5550700f3aa9016a03ceaa4b5a80f3aa9
noncomputable def c1683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1683tll c1683tlr
noncomputable def c1683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa81e6dba27554000207ab55000081e015536a2078002b50750eaaa00000e080004da8382000a000143a0e5000081e
noncomputable def c1683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x79b500c05acdb754e2d5479b6179d5a800754e541c001d53a0ea800754e2d6a001d53ab5a800754e
noncomputable def c1683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931316176694) c1683trl c1683trr
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136dc0799e6d9b50d41c0038000), (unpackWindows 14 3 5 0x2b5abab52d6b075405ad550541d5aa9d5516aa839402a80028000), c1683t⟩
theorem c1683tll_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tll.values = true := by
  decide +kernel
theorem c1683tlr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tlr.values = true := by
  decide +kernel
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1683tll c1683tlr (by decide +kernel) c1683tll_closed c1683tlr_closed
theorem c1683trl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trl.values = true := by
  decide +kernel
theorem c1683trr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683trr.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931316176694) c1683trl c1683trr (by decide +kernel) c1683trl_closed c1683trr_closed
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 588317217
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33c3b3f23038003ccc83fdc0c8ff000c0cf003c70f2
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 716317237
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100ff7f3ccccf30f3cc003c4c0ccf033330f0000c030f0c003033cc
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc03230ff7c3fd0c038cff3
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 716317257
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc30333c0cc3c333300c000c030f0cc3c3f00c
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdc00f7c03d303f7c0313cf33f3cc300c400f1
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3303cfc0f33c3cf303230ff7c3fd300c8300e
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcc0ff3ccfccf3f3fcfcc3ff3
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 716317277
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ccfcf3330f00cf3333cc303c3c0f0000c000f0c03c030f0
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fdc0ff733f13cfc7f3f130fc7c3f1c03c403f1c0fc433f1
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce0c33bc00e0c038c0ce300cb000ef0ff40032c00c8c00e
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33c33bf0ce03fcfcff3
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 716317337
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33038f0ec3cb032cccb3f203c4ccc3f30ff000c0cf00c303fd
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 716317357
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3330fcc03c4c0c00c0cf03fc0f0c
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33038f0e03cf0f20ff7032cccb3f2
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 716317377
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55000038295ee03d6ea6f7b80f5ba92aa403d6ea400055b5281000003d5e5552b80f5ba900007ab6b825750007ac8bdd4001eb2000480f583c000000006000028007aa85494001eb200000003281
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa7ab55580001eaf48395ee001d558aa9000755654ae001d55af7b8007556015403d64daf75000091e00007ac3099525000091ebaa40000e08002800050e95d4000247800c00f56c2
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266755458) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 10 3 5 0x2f7bcaf754ae554af754aea549402a80028000), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266755458) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 716317477
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c33bf0cef003b0032300c8300efcfc400f13cfc430f0000c3c0f00cff003fd
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 716317537
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7b80f5ba9632e03d6ea597b80f5ba9000003d5e54000000328100011c8ca054c600f5ba965d4001eb2000480f58bc6314001eb200001eb1ca4000000006000005639180000a001eaa2f750007ac8
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1547ac59980001eaf48365ee001d5594c60007556632e001d55af7b8007556bdd400024798c5000091e65d40002478002800050e62a40000e0aea90000382000b58e5438aa600f5646
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x563901ea7ac40038000), (unpackWindows 11 3 5 0x17bdd97bb19753185532f7532ea631402a80028000), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 716317557
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff70323038ffc00c0cf033f00f1
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 716317577
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd000c8f3f100fc433f1fcfc430f00cff0c0f0000c000f0f03c000f1
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f380ff33c33bf0ce00f38300e00338c00e300c8000ef003830ce
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 8460317217
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3f2cccb0f23038ffd33f43fd3fc00300cc0cf003c7032
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 11020317217
noncomputable def c1696tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1838ca06f750007ac8015557eeb2000000032819414001eb20b750007ac8000000006000003f07180000a001eaa21750007ac8
noncomputable def c1696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382bdee03d6ea4002bf75ba9001203d5ed4b7b80f5ba954a003d6ea405b80f5ba9942e03d6ea617b80f5ba9
noncomputable def c1696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005205) c1696tll c1696tlr
noncomputable def c1696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea900f583e85d4000247af75000091e015557e2478002bf0750ebaa40000e0800055f8382000a000143a505000091e
noncomputable def c1696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eafc272aa47abf788b751eaf96e00007ab520ef7b8007556942e001d558b7b800755685ee001d55805bd5fb556
noncomputable def c1696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453846459734) c1696trl c1696trr
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157eeafc00f53d5efc1c0038000), (unpackWindows 14 3 5 0x2f7bc2f72def285c05bdd5254a17baa17516ea941402a80028000), c1696t⟩
theorem c1696tll_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tll.values = true := by
  decide +kernel
theorem c1696tlr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tlr.values = true := by
  decide +kernel
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005205) c1696tll c1696tlr (by decide +kernel) c1696tll_closed c1696tlr_closed
theorem c1696trl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trl.values = true := by
  decide +kernel
theorem c1696trr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trr.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453846459734) c1696trl c1696trr (by decide +kernel) c1696trl_closed c1696trr_closed
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 12300317217
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x127abf7840550000382bdee03d6ea770b80f5ba985ee03d6ea400480f57b5000003d5a56f750007ac80000000ca077050007ac8000000006000028007aa885d4001eb213b800f5ba9
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55f848300007abf09ef7b8007556dc2e001d55a17b800755600007ab520ef75000091e027603d60fb705000091ebaa40000e08002800050e85d400024793b80007556
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 11 3 5 0x4eef7bc2f7dc2e9dc2f7542eadc1400240028000), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 21260317217
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382bdee03d6ea400480f57b5d42e03d6ea400000f569556a003d6ea617b80f5ba90000000ca061750007ac8bdd4001eb200028007aa80000000060000055f9180d414001eb200003f23281
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ab520c0001eafca7bdee001d55b50b800755685ee001d5580551eafd662ab403d60fa175000091ebdd40002478002d5f950ebaa40000e08002800050ed41400024795a80007556
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244388848514) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55f901ea7abc0038000), (unpackWindows 11 3 5 0x556af7bc2f7d42ead42f7542ead41402a80028000), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244388848514) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 23820317217
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82a40000e0800480f57b501540000e0a17b80f5ba996a003d6ea750b80f5ba9bdee03d6ea400064e3281bdd4001eb200000003281d414001eb2000000001800000fc9c6000028007aa885d4001eb2000000f5695
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eafca72aa47abf5980001ead48385ee001d55a5a80007556d42e001d55af7b8007556015557e647a175000091ebdd40002478002bf2750e000157e4e08002800050ed414000247952d00f583e
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206461522818) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afc80f53d5efc9c0038000), (unpackWindows 12 3 5 0x54b57bde17bea172aa52d42f7542ead41402a80028000), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206461522818) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 844317217
noncomputable def c1700tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc730f0003c700f1303c3c0f0000c000f0c03c030f0
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32c00cb03fd30ff7c3fd3cfc7f3f1f0fc433f1ccfc403fd
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1700tll c1700tlr
noncomputable def c1700trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0cf3830cecc338f0ce0c038c0cec0038c00ef003bc0ce
noncomputable def c1700trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cf3bf3ce03fcfcff3
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1700t⟩
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tll.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tlr.values = true := by
  decide +kernel
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trl.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700trr.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 9868317217
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33320cf43fdc0c80f100c0cf03fc003d
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f3cfc8c0e3c383f3
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 11148317217
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a80000382ad6a03ceaa40550000382542a03ceaa400000f36952aa003ceaa615a80f3aa90000000ca06b5500079c0000079e676150500079c00000000060000280079a88554001e7000004f33281
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b520c00480f3737000a79e553a15a800754ead6a001d53805500f38662aa0001d5380001e6eb26002c03cf2ea155000081e000a0001439505000081ead54000207950a800754e
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cf203cc0038000), (unpackWindows 10 3 5 0x2b5ac2b5542a5542b5542aa541402a80028000), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 16268317217
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffc0c8c0e0fcfcfd0ff40f100c0cf0f0f7ffd
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 17548317217
noncomputable def c1704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdffc43fdcff7ffd
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f38ccef0380cec33bcce
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tll.values = true := by
  decide +kernel
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 23948317217
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00cbf3f10cfc4f3f100ff430f0003c4c0f0000c000f0f03c003f1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33fffc33803ce03f3800ce0c33bc00e00038c00e0c038f0ce
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 1036317217
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a03ceaa40550000382b3aa03ceaa400000f3695559c03ceaa5d5a80f3aa90000000ca05d5500079c0ad54001e70000280079a8000000006000004da9180b394001e7000003523281
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a800754e000079b520ecea800754e2aac03cdcd9567000754e756a001d539d55000081ead540002078002cda950eaaa00000e08002800050eb39400020780551e6db26
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cdb36a40038000), (unpackWindows 11 3 5 0x555ab5abab5b3aaab3ab553aaab39402a80028000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1100317217
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5a80f3aa901540000e0acea80f3aa9000003cda54b6700f3aa9756a03ceaa6b5500079c00000000ca06ce500079c00000000060000280079a87554001e7000004da9281
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a001d5380001e6d4832d9c001d53acea800754e756a001d53ab55000081e000a79b6c9ace5000081eaaa00000e08002800050e7554000207805b00f3736
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969242506114) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679b40038000), (unpackWindows 10 3 5 0x5b56b5756b6754b6756aa755567280028000), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969242506114) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 1164317217
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ca80000382ad6a03ceaa40550000382b3aa03ceaa400000f3695859c03ceaa5d5a80f3aa90000000ca05d5500079c0ad54001e70000280079a8000000006000003527180b394001e70000024e3281
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a001d5380001e6d483b3aa001d53950b00f3736859c001d539d5a800754e015536a6079d55000081ead540002078002b52750e000136a4e08002800050eb3940002078aa81e6db26
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x799e6d9b52d49c0038000), (unpackWindows 12 3 5 0x542d5ad5d5ad9d52aa10b3ab553aaab39402a80028000), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 1228317217
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3c0c8c0e03c403033c03fd
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 10316645257
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c800f1c03c4c032c0c30c30c000c0c00c00c330031
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cccc30f30c00cf0c30c0cc3c0cc8c3320c03b0cc3
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 11596645257
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323fc43f1cfc7ff103c700c00c70f000c00f000330f1
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf330c0c3c30fcc33c0c303cc0cccec038c0ef33bf03
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 20556645257
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003100030c00c000c4c3f0000c003f0c0fc3c3f0
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38c0cef033b000e000c8c0320c0c8300e
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff30c3003ff00c33cf3bf3ce0030c30c3
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 21836645257
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100c83f1cfc4ff100c40f100c000cc0330f1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0c3330fcc3333bcce30cb00e30380c3
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 76709337
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c3330cc33000c00c0c303cc300c
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c380c3330f0f2c0c8332ccc8c0e
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 76789337
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc03c40ccc3303cc3cc300c00c0c300cc330c
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf0e330c3c30fcb3f2c0cb332c3c8c0e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 76797337
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc300ccc330f3000c0c300cc300c
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cc0ec0cb332c3c8f0e
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 7756645357
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3203c4c313cc7032cf3330cc33300c00c03300c30031
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cfc33c38cc3033f3f2ffcb0f23ccbf32f3c8c0e
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
