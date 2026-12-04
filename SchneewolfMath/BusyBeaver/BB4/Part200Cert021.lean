import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1686M : Machine 4 := unpackMachine4 8451135257
noncomputable def c1686tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c03c33ff30ccfc33ff00fcc33f30000c3303003cc0ff30
noncomputable def c1686tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f330f0ccfc3333ccc3fc33ff0cf3c303f0ccfc3330cc
noncomputable def c1686tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c1686tlll c1686tllr
noncomputable def c1686tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc4c031003c40cf1cff30ffccccf30f3ccfcf33ffcc
noncomputable def c1686tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf4c03df00f4cf3dc3fc4cff130fc7c3f103fc7cff1
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1686tlrl c1686tlrr
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1686tll c1686tlr
noncomputable def c1686trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ff4fcfdff3f4c3fdf33f43cfdf03f40cfd333f73cfd
noncomputable def c1686trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcbfffd0c3cb30f2f3ff43ffd3cff7f3fd33ff4fffd
noncomputable def c1686trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1686trll c1686trlr
noncomputable def c1686trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc0ff30ffcf3ff3cffc8fff233fcbcff20ffcbfff2
noncomputable def c1686trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcf03f3ccfcf00f3cc3cff0f3fcfcf
noncomputable def c1686trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1686trrl c1686trrr
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c1686t⟩
theorem c1686tlll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlll.values = true := by
  decide +kernel
theorem c1686tllr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tllr.values = true := by
  decide +kernel
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c1686tlll c1686tllr (by decide +kernel) c1686tlll_closed c1686tllr_closed
theorem c1686tlrl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlrl.values = true := by
  decide +kernel
theorem c1686tlrr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlrr.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1686tlrl c1686tlrr (by decide +kernel) c1686tlrl_closed c1686tlrr_closed
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trll_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trll.values = true := by
  decide +kernel
theorem c1686trlr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trlr.values = true := by
  decide +kernel
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1686trll c1686trlr (by decide +kernel) c1686trll_closed c1686trlr_closed
theorem c1686trrl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trrl.values = true := by
  decide +kernel
theorem c1686trrr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trrr.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1686trrl c1686trrr (by decide +kernel) c1686trrl_closed c1686trrr_closed
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 21251135257
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc3ffc3300ccc3303ff0000c3303003fc33ff0
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f103fc73fccccf30f3cc0ff30ffcc
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd03ff4cffdf3ff7c3fd303f7c0fd30ff433fd
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ffc03ff30ffc0ff20c3cb30f200fc80ff3
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 777535277
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd003c7f03d3c3f4f0cc000c3f030fc0330031
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fc3ccf3f3fcfcfc00ef00cbc0f200fc8f0f3
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 790335277
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033cf0ffc0f3000c0c30f0c3f30
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3dfcf7fcc3c33f0cf3300f1
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb032f3f4ffdfff7332
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3cc3b0cecf3bcf3
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 793535277
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf40f1f0f433d0cc4f31ff30c31f0c7f31
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f2c0380f2c3c83f2fff7032f3f43fd3ff7332
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3f33b3ce033b0ce3338cf3
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 822335277
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f0f4fcc3333cccff30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f3c3fb3fe33cf0320fc8ffdf3f43fdfff703e
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 825535277
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdffc7c3d0fc4cf1f3c4ff1ff33ccc3f33c0c00c3c3033300f1
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fffb3fe3ff8cf3c3f83f2c0fbffd0ff4ffdc0c83fe
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 21251135297
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc03f203fcc00f1000c0f0f03c33033fd
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 771135337
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20fcccfdff300f13ff4f0cfc30c0c00c000cf033ccc
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 774335377
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303ccfc33ff0f0300ccf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c383f230383ce3ff4f3d33f4ff103c4cf130f4332
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 790335377
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3c3ff000c3c30fcc000c
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e3c380f33ff403230f4f3d33f43f2
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 793535377
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c00c0c303cc0f0c
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e3038f0e3ff40f200f40fd33f43f2
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 796735377
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e3c380f300c83f23cf4cfd3ff400e
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 822335377
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f0c0333cccf3c3ff000c3c30fcc3c0c
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3e3cf80f33ff433230f4f3d33f43f2
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 825535377
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf83f233f4ffd00f80f1f333fcc3c300303033c0cfc300fd
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 828735377
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3e3ff43f23cfbfcc03c7f0c00c3c0cf330cfd
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 9731135397
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fcc3033c0c00c0c303cc0f0c
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3f3003cc0f3ff40f200f40fd33f43f2
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 22531135397
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fc3f233f4ffd0fcc0f1f333fcc3c300303033c0cfc300fd
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 790335457
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c7f3103c7ffcfcf3cfcf0c433cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3bfcef3383f233383ce3ff4cfdf3f7c3d3fc7ff1fcf7ffd
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 793535457
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f3fff43f2333bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 796735457
noncomputable def c1706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c1706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff1fcc40f1f3c4c3d
noncomputable def c1706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1706tll c1706tlr
noncomputable def c1706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e3038032f3f4ffdfff43f2
noncomputable def c1706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1706trl c1706trr
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1706t⟩
theorem c1706tll_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tll.values = true := by
  decide +kernel
theorem c1706tlr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tlr.values = true := by
  decide +kernel
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1706tll c1706tlr (by decide +kernel) c1706tll_closed c1706tlr_closed
theorem c1706trl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706trl.values = true := by
  decide +kernel
theorem c1706trr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706trr.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1706trl c1706trr (by decide +kernel) c1706trl_closed c1706trr_closed
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 822335457
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c30f0f03fc
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffd33f7cfd3ff43f2
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 825535457
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 828735457
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cfc00c3c30f0f3ffc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe3ff7ffd0fcbcfe
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 774335477
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c0fc3c3f3f0fc003f300fc000c0c030f00c0c0fc
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc8f3fdfcff403f2fc3c433fd0c3c730f13c3c733fd
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38c3cef0f3833cefc03803cef0fc8300ecc03b03ce
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcf380ff3c3fcfcff3
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 822335477
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff300fcbf03e003c400303c3f033fd
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 828735477
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f83ffd00fc80ff23fff000f1000c0f0fc3cff033fd
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fff8fffeffffbf3fefc3f833fe3cff80ffe
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 21251135497
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3f03f00fc80ff3003c400303c3f033fd
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 25091135497
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cff43ffd00fc8fffc000c0f0fc3cff000f1
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 771135537
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc83f333f40f10fc4ffd3ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 790335577
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383f30fc8ffd03c8cce03c7cfcfff033c00c3c3cfcf0cfd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 793535577
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cfc3ff3ffcf0f3f3c00c0cf03fc0cfc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce0f38fce3ff40f20cf4cfd0ff43f2
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 796735577
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce3f380f300c83f23cf4cfd3ff430e
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 822335577
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f33ff43f233fbffc03c7cfc00c3c3c0ff0cfd
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 825535577
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe3ff83f20ff4ffd33f83f1fff00f1f3f0030f0f0cfc3ff0cfd
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 828735577
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc8cfe0ff80f133f7cfc00c3c3cfff0ffd
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 8451135597
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc3f3333cffd30f4f3d33f43f2
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 9731135597
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cfc3ff3ffcf0f3f3c00c0cf03fc0cfc
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333c3cf3ff40f20cf4cfd0ff43f2
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 21251135597
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ff43f20fcfffc03c7cfc00c3c3c0ff0cfd
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 22531135597
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f20ff4ffd0fcc3f1fff00f1f3f0030f0f0cfc3ff0cfd
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 774343257
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfccf0cef03c803f2fc33bf0fdfc0f4f0fdfc0c40030f00330031003c433fd
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 774343277
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003c7303dfc0f4f031000c0c00cf0033f031
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3fc338c0f3f03cf30cec00c803f20c338f0ce
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 774343297
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fdfcff7f0fdfc0f4f0fd0cff7f031003c7c00c000c0000c0c0c700f1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3c00cc0ff3f3fccf0cefc33800cec0fcbc3f2c03380033
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 774343337
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f700c00c0c30f0c3c31
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccccef33bffd33f7cfd3ff43f2
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 774343357
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f403100c000cc030c31
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccccef3383f23ff7ffd03c80ce
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 774343497
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcff0cecc0cf30ce00fc830ce3c338f0fd003c7f03d3c0c40030300f3c03cfc0c433fd
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 774343537
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccccef33bffd0ff4ffd0fc8cfd03c7c3dc0f003033c3cf0f0c7cfd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 774343557
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c43fccff00fc00c303cc3f3c31
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd0fcbcfdf0f4cfd3ff4cce
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 8463943217
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c3100c0c30f0c00f1
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce0fcc3f2f3f4ffdfff4cce
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 14863943217
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fdcc0f7f03d303f7f031000c330303c0c400f1
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc3380ff3300ff30ce0cff403f20c338f0ce
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 21263943217
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcce0fcc3f23ff7ffd333bcfdf0f4cfdf0c403033c3cf003c43fd
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 790343237
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1fcc7f0cf0c40f10c303f0cfc00f000c0330c3c0f0c
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f38ccef338fcefff7cfd3ff7f3dffc7c3d33f43f2
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 790343277
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfdfc33c3100c030c3c300f1
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3383f33fcf3f203cb0f20fc8cce
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 790343297
noncomputable def c1739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c7330c3cc33f30c30c33c30c000c0030cc0c30330c
noncomputable def c1739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff7f0fd0cff733fdcc0f7f03d003c700f10c0f4f0fd
noncomputable def c1739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1739tll c1739tlr
noncomputable def c1739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf0cefc33800f3f0fc830ce00fcb03f230fcb30ce
noncomputable def c1739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f03cc0ff3c3fcfcff3
noncomputable def c1739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1739trl c1739trr
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1739t⟩
theorem c1739tll_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tll.values = true := by
  decide +kernel
theorem c1739tlr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tlr.values = true := by
  decide +kernel
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1739tll c1739tlr (by decide +kernel) c1739tll_closed c1739tlr_closed
theorem c1739trl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trl.values = true := by
  decide +kernel
theorem c1739trr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trr.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1739trl c1739trr (by decide +kernel) c1739trl_closed c1739trr_closed
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 790343337
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7ff1f0c7f3103c430c3c30c0c00c000cf033f0c
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fccccef338fce3ff7ffdfcf4cfdf3f43f2
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 790343357
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403d03c4f31fcc7cf130c7f0c00c430c00c03303c33c31
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f3380ce3338fce03c8ffdfff4cfdf0f7f3df3f43f2
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 790343377
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3df3c7f3103c7ff1fc3030c3c30c0c00c000cf033c31
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff380f3f33bc0e3338fce00380320fc8ffd33f7cfdfff4c0e
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 790343437
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c313fc3ff000c0cf0f3c033c
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8ccef338ffd33f7cfd0ff7ffd
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 790343457
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c7f3cf0c433c00c03303cf3f31
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f3bffd0fcbcfdfcf4cfd3ff4cce
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 790343497
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7f3c00c033c3cf3c31
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcfccefff43f23338cf3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 790343537
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f313ff3cfc0ff3ffc03f0f3cfcf03f000c00f00cf0cfc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f3383f23338fce3ff4cfdf3f7c3d0fc7ff1fcf7ffd
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 790343557
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4f3df3c7ff130f7c31fcc4f3c00c033cfcf00f1
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fccccef338fce3ff7ffd03f4cfdf3f43f2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 790343577
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d03c7cf1ffc7f3cf0c433c00c03303cf3f31
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fccccef338fce03c83f2f3f4ffdfff40ce
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 793543217
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d3fc7ff1f0f40f133c433100c3c31fcc7cf1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff383f3f3383ce3f380f20fc8ffd33f7cfdfff4cce
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 796743217
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f4f3dfcf7cfd30f7cf1ffc7f3100c3c3103c7c3d
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce333bcceff3830e3c38c0e0fc800ef03bf0e
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 2079943217
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f4ff133c43f1ffc73f0f0c70f000c00f00fc00f1
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3f3ff383330c3fcce0f383f23ff7ffd3338fce
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 806343297
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400f1fc0f73031000c3300cfc033f031
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc033f00ccf0fe00fc8c0fef03fbf0fe
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 806343337
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff7cfd3ff43f2f0f7c3103c4c0c00c000cf030cfd
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 806343497
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3f333fbffd0fcbcfef3f7c3d33f7c3100c3c3c03c4ffd
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 806343537
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffdf0f4cfdf3f7ffd
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 14895943217
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc3f33fbffd0fcbcfef3f7c3d33f7c3100c3c3003c4ffd
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 822343237
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccff7f0fd0cff7f03d003c700f13c3f7f3ccccf30f3ccf03300030c0030c0cc0cf33f031
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fc3fbc3f23c3fb03f2fcff403f230fc80ff3
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 822343257
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c733cc3cf33f3cc30f33c3cc000c003ccc0f3033cc
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f700fd303f7c0fdcc0f7f03d003c700f10c0f400fd
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f8c3f2f0fc830fefcff403f20cff733fd3cff703f2
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fc3f80ff3c3fcfcff3
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 822343277
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f10fc43cc3f30ff000c03f0ffc3fcc
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe0fcccfef3f83fe0fc80fe0ff4ffdfff70fe
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 822343337
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1ff303cc3f33c313c33c0c0c3000c00c03303033f0c
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfcfe0fc8cfe3ffbcfd3ff7f3dffc7c3d33f7ffd
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 822343357
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d3fc7ff1f3c40f133c43f10cc7fccf0c43cc00c03f03f33f31
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffe03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 822343377
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f7cf1fcc40f10fc7fcc0f30fcc333003003c00ccf333c31
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffe03cfcfefcf8cfe3ff833e0cc83f23ff7f3d33f7cfdfff4f3e
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 822343437
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffdf0f4cfdf3f7ffd
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 822343457
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff7cfd3ff43f2f0f7c3103c4ffc00c03fcfff0cfd
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 822343477
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7ffc00c03fc3ff3c31
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe3ff7ffd0fcbcfe
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 822343537
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7c3103c4ffc00c03f00ff3ffc
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffd33f7cfd3ff43f2
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 822343557
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc7ffc00c03fc3ff3c31
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffdf3f43fd3ff43f2
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 822343577
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d3ff3ffc00c03f00ff3c31
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe3ff7ffd0fcbcfe
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 825543217
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc3f23ff7ffd33f8cfdf3f40f100c3c31f0f43fd
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 828743217
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3f83f233f83fe3ff4cfdf3f40f100c3c31f0f7ffd
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 774351297
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fc833fdccff7f3fd0c0c400f1000c0000cf003300f1
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3fc33800330033b00ce3c33b0033
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 774351337
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cccf300cccfc300ccc330cc
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfd3ff40fdf3c4ff1ffc4cfd
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bccef038f0efc383ce
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 774351357
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c003300c0c330f000c3030ccc33f0
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc7c310cc4031c3303cccf30c31
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffd03c8ff103c4cf1f3c7ff1
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bccefc380ce33383ce
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 774351397
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdf3c40f133c4ff1cf330cc0f3300c00c30300333c31
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f330fcc33330cfc333ccc3ce3f38cce0fcbc0ef33bfce
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 774351437
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f3c0fccc0f000fcc03f0f030f00f3c030000c0c030cc0c0303c
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff4f3fd0c3f730fd0cff7f0f1303f730f1c03c430f13c3c7c0fd
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cefc33803cec0f3b300e3c038c3f200fcb03f2f0fc8f0ce
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3ccf38f3cefcf38cff3
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 774351457
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff403f2c03c433fdccff43031cc0c7003c000c0003cf00f000f1
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3f0338f0cef0fc800cec033bf0ce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 774351497
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0ff30c33b30ce3c33800f10cff7c03c000c0c03c3c0c403f2
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 2) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 774351537
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f3bffd0fc83fd0fc4cfd3ff7c0e
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 774351557
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc73fc03c4cf103f30fc00c3030c0f03fc
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce3f3bfce0fcbc0effc4cfd3ff7cce
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 21257551217
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73ff03ffc0c0313cfc00ff0000c033f0ccfc03ff0
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff433fd03ff4cffdf03f4c3fd300f7c03d303f7c3fd
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b300ecc338f0cecc3c803f2cfff730320c3c80ff2
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffc0ff00ffcc3ff3ff380ff33cf383fcecff38c0ff
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 14863951217
noncomputable def c1781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f700f1003f73031000c03030cc0c000f1
noncomputable def c1781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8f3fdf03f433fdccff7f3fd
noncomputable def c1781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1781tll c1781tlr
noncomputable def c1781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcff0ce300cfc0ce0c03b300e30338f0ce
noncomputable def c1781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fffff3c00ff3ff333fcfcff30ffccfff3
noncomputable def c1781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c1781trl c1781trr
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1781t⟩
theorem c1781tll_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tll.values = true := by
  decide +kernel
theorem c1781tlr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tlr.values = true := by
  decide +kernel
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1781tll c1781tlr (by decide +kernel) c1781tll_closed c1781tlr_closed
theorem c1781trl_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781trl.values = true := by
  decide +kernel
theorem c1781trr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781trr.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c1781trl c1781trr (by decide +kernel) c1781trl_closed c1781trr_closed
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 21263951217
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcf0ce03fcc33fd000c0f0f0003c403f2
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 790351237
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c0c3c300f1ccc30f000c30300cc33f0
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3383ceff3bc0e33f4ffd0fcbf0e
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 790351337
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcff0e0fcbc0ef3380f133f4c0c00c000c3c30ffd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 790351377
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcff0e003bc0ef338cfd3ff4f0c00c0c0c03c43f2
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 790351437
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f038ffd0fcbcce03c4c3c3cf3cf000c3c30ffc0cfd
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 790351457
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf10cf0f3c00c033030f3c31
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcef03bf0e33f4ffd0fc8cce
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 790351537
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef038ffd0fcbf0e0fc40fc03c4c3c00c03f03cf0cfd
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 790351557
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcceff38f0e303bc0efc38ffd03f4cfd3cf003000f0c3c03c43f2
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 790351577
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3033bc0efc3bcce3ff40f133f4c3c00c03303cf03f2
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 2079951217
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33c4ff133f73f000c3030c3c00f1
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303ffcef03bcce0f38333
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 14879951217
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3fff3bc0ef3383f33ff40f133f7cf000c3c30ffc03f2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 806351297
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03303fccf0fe303fbc0fe300cc00f10cff7f00c000c3300ccc0c403f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 806351337
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcfc3efcfbcfe3ff7ffd03c4cfdf3f43f2
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 806351377
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7fcc03c4cfdffc3c0c00c3c30f3c3ccc
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fcfbcfefffbc3efff43f230f8f3e
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 806351437
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f0f8ffd0fcbcfe33f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 806351457
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300fc8f0fefc3f800f1000c3f03cfc0c433fd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 806351497
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccf0fefc3fbf033003c433fd000c3f03cfc0c403f2
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 806351537
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fbcfefff8ffd0fc4cfdf3f43f2
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 806351557
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffe0fc8ffdfff7c3e33f7ffc03c7c3c00c3c30f3f3cfd
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 806351577
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfe0fcbc3ef3fbcfd03c4cfdf3f0030f0c3c3cfff0ffd
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 14895951217
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcff03ffc3fbf03e3c3fbf0330cff4f0fdfc3f7f031000c3f030003c403f2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 822351237
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff7f3fd0cff400f1c03c733fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff0fe03fcfc3f2c0fc8c3f23c3fb0ff3
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 822351277
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f4ccc0f303f000c0cf03fc0fcc
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3fecff8ffec3f8cfec0fbc3e03fbcfe
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 822351337
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcff3e0fcbc3ef3f80f133f4ccc00c030c3f30ffd
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 822351377
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffe0cf83f2f0fbf3e33f40f10fc4ccc00c00f03f30ffd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 822351437
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfefff83f2f3f4ffdf0f80f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 822351477
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f2f0fbcfe03c4cfd00c0cfc3ff0ffd
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 822351537
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f0f8ffd0fcbcfe0fc4ffc03c4cfc00c03f00ff0cfd
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 822351557
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefff8cfe0fcbc3ef3f83fd0fc4cfd3ff003033f03fc03c4ffd
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 822351577
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f3f83f2f0f83fe33f40f10fc4cfc00c03f03ff0ffd
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 825551217
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fbcfefff8ffd00c00f133f43f2
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 828751217
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff83f2f0f8cfd00c00f13ff4cfe
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
